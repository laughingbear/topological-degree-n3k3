# At most 1/6 for all convex shapes in 4-space, and what 1/8 now depends on (Addendum 50)

> **Since 2026-12-27:** (LOW\*) and (2C), called open below, are proved, so c\* = 1/8: [../n4-one-eighth/](../n4-one-eighth/README.md) (checked in Lean; no human has checked it). That result has no rate; for a given V the explicit bounds of this page, such as 12·|deg| ≤ 2V² − 7V, are still our best ones for all shapes.

> **Status.** Written on 25 December 2026 and revised on 26 December. It was read by sessions of Claude that did not write it, and their repairs are worked in; the last small repairs, and the lines on later Lean checks, have been read again only by the session that put them in (section 11).
>
> **Who did this and who checked it.** The statements, proofs, programs and reviews are the work of Claude (Anthropic), working with Laughing Bear. All readers were Claude too. No human has checked this work, and it is not peer-reviewed.
>
> **Lean.** Checked in Lean 4, for corners and maps in general position: 1/8 ≤ c\* ≤ 1/6, and "if the two-groups statement (2C) holds, then c\* = 1/8". (2C) itself is open, and Lean says nothing about whether it is true. Also checked in Lean, in a second set of files: Theorem 4 and the sharper bound 12|d| ≤ 2V² − 7V − M of section 3. The identity of Theorem 3, all of section 4, Theorem 13 and section 5.6 are not in Lean. Three facts are quoted, not checked (items 1 to 3 at the end of section 6).

This note follows [Paper 2](https://hexagonmath.org/2612.06868v1), which settled the constant 1/8 for cyclic polytopes, and [n4-bounds](../n4-bounds/README.md), which had the bound 3/16 for all polytopes. It replaces 3/16 by 1/6. It does not prove 1/8.

## Plain-language summary

**The question.** Take a convex shape in 4-dimensional space whose surface is made of tetrahedra, with V corners. Its surface is a 3-dimensional sphere. Send every corner to a vector in 4-space and extend over the tetrahedra. The *degree* counts how often the image of the surface wraps around the origin. How large can the degree be compared with V²? This is the case of four variables of a question of F. Bihan about systems of polynomial equations.

**What was shown.**

1. The degree is at most (2V² − 7V)/12 for every such shape and every map. So the best constant c\* lies between 1/8 and 1/6. Before, the upper bound was 3/16.
2. The proof takes one corner away. The remaining corners span a smaller convex shape, and some additional tetrahedra close the hole. How often the picture around the corner wraps can be read off these additional tetrahedra, and there are not many of them.
3. A shape that beats 1/8 must have one of three features in large number: missing edges, edges that lie in exactly three tetrahedra, or tetrahedra that the map turns over.
4. Random smaller shapes inside any shape have, on average over all sizes, a constant of at most 1/8. This does not bound c\*. Near 1/6 the map has to obey a very strict sign rule at almost all places.
5. The constant 1/8 for all shapes would follow from one statement in which no map appears: a convex shape with n corners has far fewer than n² triangles in its surface of which no two share an edge. That statement in turn is equal to a statement about two small groups of points. Both steps are proved, and Lean has checked the whole chain.

**What it does not say.** It does not prove 1/8 for all shapes. It does not prove a constant below 1/6 for all shapes. The statement in point 5 is open. If it were false, c\* could still be 1/8.

## 1. Setting and words

**Marks.** LEAN = proved in Lean 4. ONE READER, TWO READERS, THREE READERS = the proof was derived again by so many sessions of Claude that did not write it. EXACT = tested or computed by a program with whole numbers or fractions. SEARCH = found by a search, without a proof that nothing else exists.

**Shape.** P is a convex polytope in ℝ⁴ whose facets are tetrahedra, with V corners. K is its surface, oriented as a 3-sphere. E and F are the numbers of edges and of tetrahedra of K. Every triangle of K lies in exactly two tetrahedra, so K has 2F triangles, and Euler's relation V − E + 2F − F = 0 gives **F = E − V**. M = V(V−1)/2 − E is the number of *missing edges*, the pairs of corners that are not joined by an edge.

**Degree of an edge** (not to be confused with the degree of a map): the number of tetrahedra of K that contain the edge. E3 is the number of edges that lie in exactly 3 tetrahedra. β is the number of edges that do not lie in exactly 4 tetrahedra.

**Link.** The link of a corner v is the triangulated 2-sphere made of the triangles x for which v and x together form a tetrahedron of K. The link of an edge e is the closed polygon of the edges opposite to e in the tetrahedra at e.

**Map.** Every corner v gets a vector C_v in ℝ⁴. The map is extended linearly over each tetrahedron, and we assume that 0 is not in the image. Then it has a degree d.

**General position.** No five corners lie in one hyperplane, any four of the vectors C_v are linearly independent, and directions u are chosen so that no coordinate of u in a basis of four of the C_v is 0. This costs nothing: a small movement of the corners does not change K, because its facets are simplices, and a small movement of the C_v does not change d, because the image has positive distance from 0. All bounds below depend only on K and d.

**Signs.** A tetrahedron t = (a, b, c, e) of K, written in its orientation, has the sign s_t = sign det(C_a, C_b, C_c, C_e). p and q are the numbers of positive and negative tetrahedra, p + q = F. For a direction u write u = Σ c_j C_j over the four corners j of t. Then

(1) d = Σ s_t over the tetrahedra t for which all four c_j are positive, for every general u.

A reflection of ℝ⁴ changes d to −d and exchanges p and q. So bounds that contain neither p nor q need to be proved for d only, not for |d|.

**The constant.** c\* is the upper limit, as V → ∞, of (largest |d| over all shapes with V corners and all maps) / V².

**From systems of equations to maps.** This passage is Bihan's (arXiv 2610.29808, Lemma 3.1 with Theorem A). Under his half-space condition, which holds when all maximal minors are nonzero, the topological degree on the positive orthant of a system of four equations in four variables with a common support equals the degree of the map on the surface of the Newton polytope that sends each corner to its column of coefficients. Theorem C there says that only the corners matter.

## 2. Theorem 1: the bound 1/6

**Theorem 1 (LEAN for V ≥ 6, no assumption left; also TWO READERS of the hand proof).** For every shape with V ≥ 6 corners and every map,

  **12·|d| ≤ 2V² − 7V.**

Hence c\* ≤ 1/6. (For V = 5 the shape is a simplex and |d| ≤ 1, so the inequality holds there too.)

### 2.1 The hole at a corner

Let V ≥ 6, v a corner, m_v the number of its neighbours, and Q_v the convex hull of the other corners. (As V − 1 ≥ 5, Q_v is again a 4-dimensional shape whose facets are tetrahedra.) The other corners are still corners of Q_v. Every tetrahedron of K without v is a facet of Q_v, and every edge of P without v is an edge of Q_v (same supporting hyperplane). Let N_v be the set of facets of Q_v that are not in K. We call them the *hole tetrahedra* at v. Let i_v be the number of edges of Q_v that are not edges of P, and I = Σ_v i_v.

*Counts.* K has 2m_v − 4 tetrahedra at v, because a triangulated 2-sphere with m_v corners has 2m_v − 4 triangles. Q_v has V − 1 corners and E − m_v + i_v edges, so it has E − m_v + i_v − (V − 1) = F − m_v + i_v + 1 facets. F − 2m_v + 4 of them are in K. So

(2) |N_v| = m_v − 3 + i_v.

*Border and inner triangles.* Let x be a triangle of the link of v. The second tetrahedron of K at x does not contain v, so it is a facet of Q_v. The other facet of Q_v at x is not in K. So x lies in exactly one hole tetrahedron. Conversely, let a triangle x lie in exactly one hole tetrahedron. The other facet of Q_v at x is in K. The second tetrahedron of K at x is not a facet of Q_v, so it contains v, and x is in the link of v. So the 2m_v − 4 triangles of the link, the *border* triangles, lie in one hole tetrahedron each. Every other triangle of a hole tetrahedron lies in two of them; these are the *inner* triangles. Their number is

(3) (4|N_v| − (2m_v − 4))/2 = m_v − 4 + 2i_v.

Nothing is claimed about the shape of the hole (that it is a ball, or connected). Only these counts are used.

### 2.2 Counting on the hole

**Lemma 1 (pencil count).** Let x_0, …, x_n be vectors in ℝⁿ, any n of them independent. Let D_i be (−1)^i times the determinant of the others in their order. Let u lie on no hyperplane spanned by n − 1 of them. Then the sum of sign(D_i) over those i for which u is in the cone of the x_j with j ≠ i is 1 if all D_i > 0, −1 if all D_i < 0, and 0 otherwise.

*Proof.* By Cramer's rule Σ D_i x_i = 0, and all D_i are nonzero. Write u = Σ a_j x_j. All solutions of this equation are a + τD with τ real. Let J be the set of τ with a + τD ≥ 0. It is a closed interval, possibly empty or unbounded. By the choice of u two coordinates of a + τD never vanish together. So u is in the cone without x_i exactly if the τ with a_i + τD_i = 0 is an end point of J. Each end point belongs to exactly one i, and J is not a single point. The end point is the lower one if D_i > 0 and the upper one if D_i < 0. If all D_i > 0, J is a half-line with a lower end only. If all D_i < 0, it has an upper end only. Otherwise J is empty or has one end of each kind. ∎

Orient the facets of Q_v as its boundary. Tetrahedra of K without v have the same orientation in both. For a hole tetrahedron T and a triangle x = (a, b, c) of T, written in the orientation that T induces on it, call x *positive from T* if det(C_v, C_a, C_b, C_c) > 0, otherwise negative.

- If x is a border triangle, it is positive from T exactly if the tetrahedron v + x of K is positive. (The second tetrahedron t′ of K at x is a facet of Q_v too. So v + x and T both induce on x the orientation opposite to that of t′.)
- An inner triangle gets opposite orientations from its two hole tetrahedra. So it is positive from exactly one of its two sides.

Let a(T) be the number of positive triangles of T, and c(T) = 1 if a(T) = 4, c(T) = −1 if a(T) = 0, c(T) = 0 otherwise.

**Lemma 2.** For a general direction u let W_v(u) be the sum of s_t over the tetrahedra t of K at v for which c_j > 0 for all corners j of t other than v. Then W_v(u) = Σ_(T in N_v) c(T). So it does not depend on u. We call it w_v.

*Proof.* Work in the 3-dimensional quotient of ℝ⁴ by the line of C_v. A tetrahedron t = v + x counts in W_v(u) exactly if the image of u is in the cone of the three images of x. Add, over all hole tetrahedra T and all triangles x of T, the sign of x from T times [the image of u is in the cone of x]. The two terms of an inner triangle cancel, and the border triangles give W_v(u). For a fixed T = (x_0, …, x_3), written in its orientation, the orientation induced on the triangle opposite x_i is (−1)^i times the order of the others. So the signs of the four triangles are the signs of the D_i in Lemma 1 with n = 3, and T gives c(T). ∎

**Lemma 3.** For a general direction u let A_k be the sum of s_t over the tetrahedra t of K for which exactly k of the four coordinates c_j are negative. Then Σ_v w_v = 4d + A_1. The number A_1 does not depend on u, A_1 = A_3, and 2|A_1| ≤ F. In particular 4d ≤ Σ_v w_v + q/2.

*Proof.* The number of corners v of t for which all other coordinates are positive is 4 if no coordinate is negative, 1 if exactly one is, and 0 otherwise. So Σ_v W_v(u) = 4d + A_1(u). The left side and d do not depend on u, so A_1 does not. Replacing u by −u exchanges A_1 and A_3. So 2|A_1| = |A_1| + |A_3| ≤ F, because the two sums run over different tetrahedra. For the same reason 2A_1 = A_1 + A_3 ≥ −q. ∎

(The counts A_k, their independence of u, the symmetry A_k = A_(4−k) and the relation Σ_v w_v = 4d + A_1 are not ours: they are equation (3.1) and Corollary 3.2 of A. Hattori and M. Masuda, *Theory of multi-fans*, Osaka J. Math. 40 (2003), 1–68, arXiv math/0106229, in the case of the multi-fan given by the vertex map. The proof here is written for this setting.)

### 2.3 Missing edges

**Lemma 4.** A missing edge ab is an edge of Q_v for at most four corners v. If V ≥ 7, for at most three. So I ≤ 4M, and I ≤ 3M for V ≥ 7.

*Proof.* Project along the line ab to ℝ³. The points a and b go to one point o. The images of the other corners are different points, and o is in no plane through three of them, since otherwise five corners would lie in one hyperplane. The segment ab is an edge exactly if o is not in the convex hull of the images of the other corners. The same holds after a corner v other than a, b is removed. As ab is missing, o lies in that hull, so by Carathéodory's theorem o is inside a tetrahedron with corners x_1, …, x_4 among the images. If the removal of v makes ab an edge, then v is one of these four. If V ≥ 7, there is a fifth image point y. The vectors o − x_j span ℝ³ and have a relation with positive coefficients, so y − o is a combination with coefficients ≥ 0 of three of them, say of all but o − x_i. Then o is a convex combination of y and the three x_j with j ≠ i. So the removal of x_i does not make ab an edge, and at most three corners remain. ∎

### 2.4 Proof of Theorem 1

For a = 0, 1, 2, 3, 4 the value c is −1, 0, 0, 0, 1 and (a − 1)/3 is −1/3, 0, 1/3, 2/3, 1. So c(T) ≤ (a(T) − 1)/3. Let p_v be the number of positive tetrahedra of K at v. Border triangles contribute p_v to Σ a(T), and inner triangles contribute 1 each. By (2) and (3)

(4) Σ_(T in N_v) a(T) = p_v + m_v − 4 + 2i_v, and w_v ≤ ((p_v + m_v − 4 + 2i_v) − (m_v − 3 + i_v))/3 = (p_v + i_v − 1)/3.

Every tetrahedron has four corners, so Σ_v p_v = 4p. With Lemma 3 and p = F − q,

(5) 12d ≤ 4p + I − V + (3/2)q = 4F + I − V − (5/2)q ≤ 4F + I − V.

With I ≤ 4M, F = E − V and M = V(V−1)/2 − E this is 12d ≤ 4E − 4V + 2V(V−1) − 4E − V = 2V² − 7V. Reflecting gives the same for −d. ∎

**Where convexity is used.** The hole is filled without additional corners and with facets of a convex shape (2.1), and the count of missing edges (2.3) uses separation in space. The proof does not carry over to arbitrary triangulated 3-spheres or 3-manifolds.

### 2.5 The lower bound 1/8

**Theorem 2 (LEAN, no assumption left; the value was published earlier in n4-bounds).** For every V ≥ 5 some shape with V corners has a map of degree at least C(⌊(V−1)/2⌋, 2). So c\* ≥ 1/8.

*Proof (a short form found while the statement was put into Lean).* Take the corners v_i = (i, i², i³, i⁴), 0 ≤ i < V. Their hull is a cyclic polytope. By Gale's evenness condition its facets are the sets {i, i+1, j, j+1} with i + 1 < j, and the sets {0, i, i+1, V−1}. Send v_i to C_i = (−1)^i (1, i, i², i³), and take u = (1, V, V², V³). Let a < b < c < e be the corners of a facet. By Lagrange interpolation at the point V, the coordinates of u in the vectors (1, i, i², i³), i = a, b, c, e, have the signs −, +, −, +. So the coordinates in the C_i are all positive exactly if a and c are odd and b and e are even. The facets {i, i+1, j, j+1} with i < j both odd satisfy this. Facets with a = 0 do not. All facets of the first type, in increasing order, have the same orientation (each block of two consecutive corners is even), the determinant of the four vectors (1, i, i², i³) is positive, and the four signs (−1)^i multiply to 1. So each of these facets counts with the same sign, and none cancels. The number of odd i with 1 ≤ i ≤ V − 2 is ⌊(V−1)/2⌋. This gives C(⌊(V−1)/2⌋, 2). ∎

## 3. An exact identity, and what a shape above 1/8 needs

**Theorem 3 (ONE READER; EXACT tests).** Let V ≥ 6, let N1(v) and N3(v) be the numbers of hole tetrahedra T at v with a(T) = 1 and a(T) = 3, and q_v the number of negative tetrahedra of K at v. Then

(6) w_v = (m_v − 2 − q_v)/2 + (N1(v) − N3(v))/2.

*Proof.* Σ (a(T) − 2) over N_v equals 2N4 + N3 − N1 − 2N0, and N4 − N0 = w_v. By (4) and (2) the same sum is p_v + m_v − 4 + 2i_v − 2(m_v − 3 + i_v) = p_v − m_v + 2. With p_v = 2m_v − 4 − q_v this is m_v − 2 − q_v. So 2w_v = m_v − 2 − q_v + N1 − N3. ∎

**Theorem 4 (LEAN; ONE READER of a hand proof, a further reader of the full proof below; EXACT tests).** For V ≥ 6

(7) **4d ≤ E − 2V + I + E3 + q/2**, and I ≤ 3M for V ≥ 7.

*Proof.* Fix v. Let ℓ_v be the number of edges at v that lie in exactly 3 tetrahedra, and n_j the number of hole tetrahedra at v with exactly j inner triangles. By (2) and (3), Σ (j − 2)n_j = 2(m_v − 4 + 2i_v) − 2(m_v − 3 + i_v) = 2i_v − 2, that is

(8) n_3 + 2n_4 = n_1 + 2n_0 + 2i_v − 2.

*Claim: n_1 + 2n_0 ≤ ℓ_v.* A tetrahedron T with exactly one inner triangle has three border triangles. They meet at the corner u of T opposite the inner triangle. These three triangles of the link of v close up around u, so they are all triangles of the link at u, and the edge vu lies in exactly three tetrahedra. Different T give different u, because the three link triangles at u lie in one T only. If n_0 > 0, some T has four border triangles. They form a whole 2-sphere, so they are the whole link of v. Then m_v = 4 and ℓ_v = 4. The four border triangles all lie in T, so n_1 = 0 and n_0 = 1, and 2 ≤ 4.

*Bound for N1(v).* A tetrahedron T with a(T) = 1 has three negative triangles. If T has j ≤ 2 inner triangles, at least 3 − j ≥ 1 of its negative triangles are border triangles. Each negative border triangle belongs to one T and to one negative tetrahedron of K at v. So at most q_v tetrahedra with a(T) = 1 have j ≤ 2. The others have j ≥ 3. With (8) and the claim

N1(v) ≤ q_v + n_3 + n_4 ≤ q_v + n_1 + 2n_0 + 2i_v − 2 ≤ q_v + ℓ_v + 2i_v − 2.

*Sum.* Σ m_v = 2E, Σ q_v = 4q, Σ ℓ_v = 2E3. Lemma 3 and (6) give
4d ≤ Σ w_v + q/2 ≤ (E − V − 2q) + (4q + 2E3 + 2I − 2V)/2 + q/2 = E − 2V + I + E3 + q/2. ∎

**Consequence.** E ≤ V²/2, so E − 2V alone gives 1/8. A family of shapes and maps (with d > 0) whose constant stays above 1/8 by a fixed amount needs order V² missing edges, or order V² edges in exactly 3 tetrahedra, or order V² negative tetrahedra.

**Sharper form of Theorem 1 (LEAN; TWO READERS of the hand proof).** For V ≥ 7, (5) with I ≤ 3M gives 12|d| ≤ 4F + 3M − V = 2V² − 7V − M. The constant stays 1/6.

## 4. Averages over smaller shapes, and a rule near 1/6

### 4.1 Tools

For a hole tetrahedron T at v let S = v ∪ T. It is a 4-dimensional simplex with five facets. Orient them as the boundary of S. For a corner i of S let λ_i be the sign of the facet opposite i (sign of the determinant of its four vectors in this orientation). So a(T) is the number of positive λ_i with i in T.

(T1) K(P) − K(Q_v) = Σ_(T in N_v) ∂(v ∪ T), as sums of oriented tetrahedra. The tetrahedra through v over inner triangles cancel. Those over border triangles are the tetrahedra of K at v. T itself appears with the orientation opposite to the one it has on Q_v. So T is negative on Q_v exactly if λ_v > 0. Moreover, with A_1 counted on each surface,

A_1(P) − A_1(Q_v) = Σ_(T in N_v) g(v, T), where g(v, T) = A_1(∂S).

(T2) g = 1 if at least four of the five λ are positive, g = −1 if at least four are negative, g = 0 otherwise.
*Proof.* As in Lemmas 2 and 3, for the closed surface ∂S: by Lemma 1 with n = 3 the count at the corner i of S is c_i = 1 if all λ_j with j ≠ i are positive, −1 if all are negative, 0 otherwise. So Σ_i c_i = 4d(∂S) + A_1(∂S). By Lemma 1 with n = 4, d(∂S) is 1, −1 or 0 according to whether all five λ are positive, all are negative, or neither. All positive: g = 5 − 4 = 1. Exactly one negative: g = 1 − 0 = 1. Two or three negative: 0. The rest by symmetry. ∎

### 4.2 The average theorem

**Theorem 5 (ONE READER; EXACT tests by two programs).** For V ≥ 6: 8d + 2A_1(P) − Σ_v (A_1(P) − A_1(Q_v)) ≤ Σ_v |N_v| = 2E − 3V + I.

*Proof.* By Lemma 3 and (T1) the left side is Σ_(v,T) (2c(T) − g(v, T)). If c = 1, at least four λ are positive, so g = 1 and 2c − g = 1. If c = 0, then −g ≤ 1. If c = −1, then g = −1 and 2c − g = −1. So every term is at most 1. ∎

For 5 ≤ s ≤ V let d_s be the average degree of the map on the convex hull of a random set of s corners of P.

**Theorem 6 (ONE READER; EXACT tests by two programs).** For 5 ≤ r < V

  **Σ_(s = r+1..V) (1/(s−2))·( d_s/(s(s−1)) − 1/8 ) ≤ 1/8.**

*Proof.* Let a_s and m_s be the averages of A_1 and of the number of missing edges over random sets of s corners. A random set of s corners with a random corner removed is a random set of s − 1 corners. For one shape with s corners, Σ_v i_v is (s − 2) times its number of missing edges minus Σ_v (missing edges of Q_v). So on average Σ_v |N_v| = s(s−1) − 2m_s − 3s + (s−2)m_s − s·m_(s−1) = s(s−1) − 3s + (s−4)m_s − s·m_(s−1). Theorem 5 gives for s ≥ 6

8d_s + 2a_s − s(a_s − a_(s−1)) ≤ s(s−1) − 3s + (s−4)m_s − s·m_(s−1).

Divide by s(s−1)(s−2) and put b_s = a_s/(s(s−1)), n_s = m_s/(s(s−1)). This becomes

8d_s/(s(s−1)(s−2)) ≤ 1/(s−2) + (b_s − b_(s−1)) + (n_s − n_(s−1)).

By Lemma 3 |b_s| ≤ 1/4, because F ≤ s(s−1)/2, and 0 ≤ n_s ≤ 1/2. Add from s = r + 1 to V: the b-terms give at most 1/2 and the n-terms at most 1/2. Divide by 8. ∎

**Consequences.** (i) In every window r < s ≤ V there is a size s with d_s ≤ s(s−1)·(1/8 + 1/(8·ln((V−1)/(r−1)))). (ii) If a family has d_s ≥ c·s² at all sizes from r to V, with V/r → ∞, then c ≤ 1/8. (iii) If c\* > 1/8, then in the best shapes the scaled degree of random smaller shapes must fall below 1/8 + o(1) somewhere in every long range of sizes.

**What it does not give:** c\* itself. The best maps on cyclic polytopes are fragile in the same way. In random samples (exact degrees) at V = 48, d/s² is 0.110 for the full shape, 0.071 at 38 corners and 0.039 at 24. So this is neither a sign for nor against a shape above 1/8.

### 4.3 The rule near 1/6

Put D(P) = A_1(P) + q/2. Since A_1 = (A_1 + A_3)/2, D is half the number of positive tetrahedra with an odd number of negative coordinates at u, plus half the number of negative tetrahedra with an even number. So D ≥ 0 term by term, for every u, and D does not depend on u. Let H(u) be the sum of the same terms over all pairs (v, T), each T with its orientation on Q_v. So H ≥ 0 too. Let *even* be the number of pairs (v, T) with an even number of positive λ.

**Lemma 5 (ONE READER; EXACT tests).** For V ≥ 6: 2H(u) + even = 8D(P) + I − V.

*Proof.* By (T1), Σ_v A_1(Q_v) = V·A_1(P) − Σ g. Tetrahedra of K stay on Q_v if v is not one of their corners, and contribute (V − 4)·A_1(P) to it. By (T1) the hole tetrahedra that are negative on Q_v are those with λ_v > 0. So H = 4A_1(P) − Σ g + ½·#{λ_v > 0}. For each of the ten pairs (sign of λ_v, a) one checks

g − ½[λ_v > 0] = (a − 3)/2 + ½[number of positive λ is even].

(For λ_v > 0 and a = 4, 3, 2, 1, 0 both sides are ½, ½, −½, −½, −3/2. For λ_v < 0 they are 1, 0, 0, −1, −1.) By (4), Σ a = 4p + 2E − 4V + 2I, and there are 2E − 3V + I pairs. So Σ (a − 3) = 4p − 4E + 5V − I, and 2H + even = 8A_1 − 4p + 4E − 5V + I. Insert E = p + q + V: this is 8A_1 + 4q − V + I. ∎

**Theorem 7 (ONE READER; EXACT tests).** Let V ≥ 7, d ≥ 0 and 12d = 2V² − 12ηV². Then all but at most 36ηV² pairs (v, T), T a hole tetrahedron at v, have one of two patterns:

- **(5)** all five λ are positive;
- **(1)** exactly one λ is positive, and it is λ_x for a corner x of T (so λ_v < 0).

About 2V²/3 pairs are of type (5) and V²/3 of type (1), up to O(η)V² + O(V).

*Parity.* Fix a corner z and leave out the tetrahedra that contain z. Up to O(η)V² + O(V) exceptions, the number of negative coordinates of C_z in the basis of a tetrahedron t is even if t is in K or is a hole tetrahedron of type (1), and odd if t is a hole tetrahedron of type (5).

*Proof.* Let def(T) = a − 1 − 3c(T). Its values for a = 0, …, 4 are 2, 0, 1, 2, 0, so def ≥ 0. As in 2.4, 3Σ w_v = 4p + I − V − Σ def. With Σ w_v = 4d + D − q/2 (Lemma 3), F = V(V−1)/2 − M − V and p = F − q,

(9) 7V + M + (3M − I) + (5/2)q + 3D + Σ def = 2V² − 12d = 12ηV².

All terms on the left are ≥ 0 (Lemma 4 for 3M − I). A pair that follows neither pattern has def ≥ 1 or an even number of positive λ: if def = 0, then a = 4 or a = 1, and an odd number of positive λ then forces λ_v > 0 in the first case and λ_v < 0 in the second. By Lemma 5 there are at most Σ def + even ≤ Σ def + 8D + I ≤ 36ηV² such pairs, since I ≤ 3M and every weight is at most three times the one in (9). Shares: by (9) E = V²/2 and p = V²/2 up to O(η)V² + O(V). So there are about V² pairs, and Σ a is about 3V². With x pairs of type (5) and y of type (1), x + y = V² and 4x + y = 3V². Parity: put u = C_z, moved a little. D and H are sums of terms 0 or ½, and by (9) and Lemma 5 both are O(η)V². A positive tetrahedron gives 0 exactly if its number of negative coordinates is even, a negative one exactly if it is odd. Almost all tetrahedra of K are positive. Type (1) is positive on Q_v and type (5) negative, by (T1). ∎

**Theorem 8 (ONE READER; EXACT tests).** For V ≥ 6, D(P) − (average over v of D(Q_v)) = (even + V − I)/(2V).

*Proof.* Σ_v D(Q_v) = (V − 4)·D(P) + H. So Σ_v (D(P) − D(Q_v)) = 4D − H = (even + V − I)/2 by Lemma 5. ∎

**Consequence for shapes with all edges present.** All smaller shapes then have all edges too, so I = 0 at every size, and the average of D grows by at least ½ with every corner. So D(P) ≥ (V − 5)/2, and (9) gives 12d ≤ 2V² − 8.5V + 7.5 for V ≥ 7.

**In words.** "An odd number of the five λ is positive" says that the orientation of the five corners equals the product of the signs of the five determinants of their vectors. Near 1/6 this holds for almost all pairs (v, T).

## 5. What 1/8 now depends on

### 5.1 The chain

| step | statement |
|---|---|
| Theorem 9 | If only o(V²) edges do not lie in exactly 4 tetrahedra, then \|d\| ≤ V²/8 + o(V²) |
| Theorem 10 | The number of such edges is small if only few triangles have three edges that each lie in few tetrahedra |
| Theorem 11 | There are only few such triangles if a shape never has order n² triangles of which no two share an edge |
| Theorem 12 | That holds for all shapes if and only if it holds for two small groups of points |

L(n) is the largest number of triangles, no two with a common edge, in the surface of a shape with at most n corners. Counting pairs of corners gives L(n) ≤ n(n−1)/6. **(LOW\*)** is the statement L(n) = o(n²): L(n) becomes smaller than every fixed share of n². It is open.

### 5.2 Theorem 9: few edges of degree other than 4

**Theorem 9 (LEAN, for finite sets of tetrahedra in which every triangle lies in exactly two and the links of corners are planar; ONE READER and a second pass in an audit).** Let K be a closed oriented triangulated 3-manifold with V corners, F tetrahedra, and β edges that do not lie in exactly 4 tetrahedra. For every vertex map and every whole number m ≥ 1

  **|d| ≤ F/4 + 6F/m + 9m²V + 126m²β.**

Here general position only means: the four vectors of every tetrahedron are independent, and z is a vector outside the span of any three vectors of a tetrahedron. Put cov(a, b, c, e; z) = sign det(a, b, c, e) if z is a combination of a, b, c, e with positive coefficients, and 0 otherwise. Then d = Σ_t q(t), where q(t) is cov of the four vectors of t in positive order. (In this proof q(t) is this value, not a number of negative tetrahedra.) In particular |d| ≤ F.

**The two-polygon bound (Paper 2, Theorem 6.1 with Proposition 3.2; LEAN).** Let a_i (i mod L) and b_j (j mod L′) be closed polygons, L, L′ ≥ 3, given by any vectors of ℝ⁴, repetitions allowed. If for every pair (i, j) the five determinants formed from a_i, a_(i+1), b_j, b_(j+1), z (omit one of the five) are nonzero, then |Σ_(i,j) cov(a_i, a_(i+1), b_j, b_(j+1); z)| ≤ LL′/4.

**Flags.** A *flag* is an ordered quadruple f = (x, x′; b, b′) whose set is a tetrahedron t(f). Each tetrahedron has 24 flags. The cross edges of f are xb, xb′, x′b, x′b′. f is *good* if its four cross edges have degree 4. This depends only on the splitting of the tetrahedron into the two opposite edges xx′ and bb′, and a splitting carries 8 flags. Let G be the set of good flags, g(t) the number of good flags of t, and b_t the number of edges of t of degree not 4. A splitting is good exactly if all edges of t of degree not 4 are among its two opposite edges. So b_t = 0 gives g = 24. b_t = 1, or b_t = 2 with opposite edges, gives g = 8. All other tetrahedra have g = 0 and are called *bad*; they have two edges of degree not 4 at one corner. Let c be the number of bad tetrahedra and c_0, c_1 the numbers with b_t = 0, 1. Then |G| = 8(F − c) + 16c_0 ≤ 8F + 16c_0.

**Lemma 6.** c ≤ 12β and 2c_0 + c_1 ≤ 4V + 44β.

*Proof.* A bad tetrahedron contains two edges va, vb of degree not 4. Then ab is an edge of the link of v joining two of the β_v corners u with vu of degree not 4. A simple planar graph on β_v points has at most 3β_v edges. So there are at most Σ 3β_v = 6β such triangles vab, each in two tetrahedra. Next, the sum of all edge degrees is 6F, so Σ b_t = 6F − 4(E − β) = 2F − 4V + 4β, that is Σ_t (2 − b_t) = 4V − 4β. A tetrahedron with b_t ≥ 3 is bad, and b_t − 2 ≤ 4. So 2c_0 + c_1 = 4V − 4β + Σ max(b_t − 2, 0) ≤ 4V − 4β + 48β. ∎

**Moves.** For a flag f = (x_0, x_1; b_0, b_1) let Hf = (x_1, x_2; b_0, b_1), where x_2 is the corner opposite x_0 across the triangle x_1b_0b_1, and Uf = (x_0, x_1; b_1, b_2), where b_2 is the corner opposite b_0 across x_0x_1b_1. Every triangle is in exactly two tetrahedra, so H and U are defined on all flags and are bijections.

*Commuting.* If x_1b_1 has degree 4, then UHf = HUf. The link of x_1b_1 is a 4-cycle. It contains the edges x_0b_0 (from f), b_0x_2 (from Hf), x_0b_2 (from Uf), with x_0 ≠ x_2 and b_0 ≠ b_2. So it is x_0, b_0, x_2, b_2. Now UHf = (x_1, x_2; b_1, y) with y the neighbour of x_2 on it other than b_0, so y = b_2. And HUf = (x_1, y′; b_1, b_2) with y′ the neighbour of b_2 other than x_0, so y′ = x_2.

*Orientation.* Let ε(f) = 1 or −1 according as (x_0, x_1, b_0, b_1) is positively ordered in K or not. The two tetrahedra at a triangle induce opposite orientations on it. So (x_2, x_1, b_0, b_1) has the sign −ε(f), and (x_1, x_2, b_0, b_1) has the sign ε(f). In the same way for U. So ε(Hf) = ε(Uf) = ε(f).

**Rectangles.** f is *full* if U^jH^if is good for all 0 ≤ i, j < m. Φ ⊆ G is the set of full flags. Let f be full. Define x_i by H^if = (x_i, x_(i+1); b_0, b_1) for 0 ≤ i < m, and b_j by U^jf = (x_0, x_1; b_j, b_(j+1)) for 0 ≤ j < m. Then U^jH^if = (x_i, x_(i+1); b_j, b_(j+1)) for all 0 ≤ i, j < m. First, HU^jH^if = U^jH^(i+1)f for i + 1 < m: pull H through one U at a time; each exchange is made at a flag U^kH^if with k < j, which is good. Now U does not change the first pair, so the first pair of U^jH^if is (x_i, x_(i+1)). H does not change the second pair, so the second pair of U^jH^if = H^iU^jf is (b_j, b_(j+1)). Repetitions among the x_i or among the b_j are allowed.

**Lemma 7.** For full f let S(f) = Σ_(0 ≤ i,j < m) cov(x_i, x_(i+1), b_j, b_(j+1); z), with x_i written for its vector. Then |S(f)| ≤ m²/4 + 5m + 5.

*Proof.* Take vectors w, w′ and the closed polygons (x_0, …, x_m, w) and (b_0, …, b_m, w′), each with m + 2 ≥ 3 edges. Of the (m+2)² pairs of edges, m² give S(f). The other 4m + 4 contribute at most 1 each in absolute value. So the two-polygon bound gives |S(f)| ≤ (m+2)²/4 + 4m + 4 if the determinants are nonzero for suitable w, w′. The quadruples of two genuine edges are tetrahedra of K. Every other quadruple consists of w or w′ or both and of corners that lie in one tetrahedron. A determinant that contains w or w′ has as its other entries vectors of one tetrahedron, possibly together with z. These are independent by the choice of z. So the determinant is not identically zero as a polynomial in (w, w′). A determinant without w and w′ occurs only when the single added vector of the quadruple is the omitted one. It is the determinant of z and three vectors of a tetrahedron, which is nonzero. So almost every (w, w′) works. ∎

**Proof of Theorem 9.** Since |d| ≤ F, let m ≥ 9; for m ≤ 8 we have 1/4 + 6/m ≥ 1. cov changes its sign under odd permutations, so ε(h)·cov(h; z) = q(t(h)) for a flag h. Write q(h) = q(t(h)). For f in Φ, ε(f)S(f) = Σ_(i,j) q(U^jH^if). For fixed (i, j) the map U^jH^i is injective and maps Φ into G, so its image misses exactly |G| − |Φ| elements of G. Average over the m² pairs (i, j):

(10) |Σ_(h in G) q(h)| ≤ |Φ|(1/4 + 5/m + 5/m²) + |G| − |Φ|.

Moreover

(11) |8d − Σ_(h in G) q(h)| ≤ Σ_t |8 − g(t)| = 8c + 16c_0.

*Good flags that are not full.* Let N be the number of flags h not in G with H⁻¹h in G or U⁻¹h in G. Let f be good and not full. If some H^if, 0 < i < m, is not good, take the least such i and h = H^if. Otherwise all H^if are good, and for some i there is a least j in [1, m−1] with h = U^jH^if not good. In both cases h is counted in N, and (i, j, h) determines f. So |G| − |Φ| ≤ m²N.

*Bound for N.* If t(h) is bad, there are 24 flags h for each tetrahedron. Otherwise let h = (x_1, x_2; b_0, b_1) with H⁻¹h = (x_0, x_1; b_0, b_1) good. Then x_1b_0 and x_1b_1 have degree 4, so one of x_2b_0, x_2b_1 has not. Its opposite edge in t(h) is x_1b_1 or x_1b_0, of degree 4. Since t(h) is not bad, its edges of degree not 4 lie in one opposite pair, so b_t = 1 there. For U the same with the roles exchanged. A tetrahedron with b_t = 1 has 16 flags that are not good. So N ≤ 24c + 16c_1.

*Conclusion.* For m ≥ 9, 5/m + 5/m² ≤ 6/m, and the bracket in (10) is below 0.87. With c ≤ 12β, c_0 ≤ 2V + 22β, c_1 ≤ 4V + 44β,

8|d| ≤ (8F + 16c_0)(1/4 + 5/m + 5/m²) + m²(24c + 16c_1) + 8c + 16c_0
 ≤ 2F + 48F/m + 30(2V + 22β) + m²(64V + 992β) + 96β.

So |d| ≤ F/4 + 6F/m + m²(8V + 124β) + 7.5V + 94.5β ≤ F/4 + 6F/m + 9m²V + 126m²β, since m² ≥ 81. ∎

For shapes F = E − V ≤ V(V−3)/2, so F/4 < V²/8. If β = o(V²), then letting V and then m go to infinity gives |d| ≤ V²/8 + o(V²).

### 5.3 Theorem 10: edges and low triangles

For D ≥ 4 let T_D be the number of triangles of K whose three edges all have degree smaller than D.

**Theorem 10 (LEAN, same setting as Theorem 9; ONE READER and a second pass in an audit).** On every closed triangulated 3-manifold and for D ≥ 4, β ≤ 27·T_D + 990·F/D.

*Proof.* Call an edge *high* if its degree is at least D, otherwise *low*. Let H be the set of high edges. The sum of all degrees is 6F, so |H| ≤ 6F/D. A triangle with at least two high edges has a corner v with two high edges va, vb, and then ab is an edge of the link of v between two of the h_v high neighbours of v. The link is planar, so there are at most Σ 3h_v = 6|H| ≤ 36F/D of these. Call a triangle *regular* if it has exactly one high edge, and a tetrahedron regular if its four triangles are regular. There are at most T_D + 36F/D irregular triangles. Let B consist of H and all edges of irregular tetrahedra. Each irregular triangle lies in two tetrahedra, whose union has 9 edges. So |B| ≤ 6F/D + 9T_D + 324F/D = 9T_D + 330F/D.

Let xb be an edge not in B, and y a corner of its link. The triangle xby is regular and xb is low, so exactly one of xy, by is high. Give y the label x or b accordingly. Let y, y′ be neighbours on the link of xb. If both had the label x, the triangle xyy′ of the regular tetrahedron xbyy′ would have two high edges. The same for b. So the labels alternate round the cycle, and the degree of xb is even. A regular tetrahedron has exactly two high edges, opposite to each other, so it has at most four edges outside B, and every tetrahedron with an edge outside B is regular. Hence the sum of the degrees over the at least E − |B| edges outside B is at most 4F, and the sum of (degree − 4) over them is at most 4F − 4E + 4|B| < 4|B|. These degrees are even and at least 3, so each term is 0 or at least 2. So fewer than 2|B| edges outside B have degree not 4. With B itself, β ≤ 3|B|. ∎

### 5.4 Theorem 11: low triangles and triangles without a common edge

Let λ(P) be the largest number of triangles of K, no two with a common edge.

**Theorem 11 (the two inequalities: LEAN, on every finite closed surface of tetrahedra; the last sentence on paper; ONE READER and a second pass in an audit).** For D ≥ 4: T_D/(3D − 5) ≤ λ(P) ≤ T_D + 6F/D. Hence L(n) = o(n²) if and only if T_D = o(V²) for every fixed D, over all shapes.

*Proof.* Lower bound for λ: a triangle counted in T_D has three edges, each in at most D − 1 triangles. So at most 3(D − 2) other triangles share an edge with it. Choose such triangles one after another, each time deleting the chosen one and all that share an edge with it. Each step deletes at most 3D − 5. Upper bound: take triangles no two of which share an edge. Each has either three edges of degree < D, or an edge of degree ≥ D. In the second case choose one such edge; different triangles have different ones, and there are at most 6F/D of them. Equivalence: one direction is the lower bound. For the other, given δ > 0 take D ≥ 6/δ; then 6F/D ≤ δV²/2. ∎

**Corollary (LEAN, `degree_le`).** For every shape with V corners, every map and all whole numbers m ≥ 1, D ≥ 4, by F ≤ V²/2,

(12) |d| ≤ F/4 + 3V²/m + 9m²V + 126m²( 27(3D − 5)·L(V) + 495V²/D ).

So **if L(n) = o(n²), then c\* = 1/8**, and the limit exists. Given δ > 0, choose m with 3/m < δ/4, then D with 126·495·m²/D < δ/4, then V so large that 9m²/V and 126·27·(3D−5)·m²·L(V)/V² are both below δ/4.

### 5.5 Theorem 12: two small groups of points are enough

It is convenient to use vectors in ℝ⁵; one should think of the vectors (1, x), x a corner.

**Configuration:** a finite set X of vectors in ℝ⁵, any five of them independent, all in one open half-space. **Face:** a triple {a, b, c} in X such that some linear function vanishes at a, b, c and is positive on the rest of X. **Edge-disjoint family:** a set of faces, no two with two common elements. L(n) is the largest size of such a family in a configuration of at most n vectors. (Scaling every vector to height 1 turns this into the L(n) above: triangular faces of the hull of points in general position in ℝ⁴. Points that are not corners are allowed and change nothing.)

Two facts are used. (F1) An invertible linear map of all of X, and multiplication of single vectors by positive numbers, keep configurations, faces and edge-disjoint families. (F2) If vectors are deleted, the rest is a configuration, and a face whose three vectors are left is still a face.

**Two groups.** For open balls O_1 around e_1 and O_2 around e_2 let λ_2(n) be the largest edge-disjoint family of faces {a, a′, b} with a, a′ in A and b in B, over all configurations A ∪ B of at most n vectors with A in O_1 and B in O_2. **(2C)** is the statement: λ_2(n) = o(n²) for some such balls.

**Theorem 12 (LEAN; ONE READER of the clean proof and a second pass in an audit).** (2C) holds if and only if L(n) = o(n²). More exactly, there is a constant C_0, which depends only on the balls, with

(13) L(n) ≤ K(n/K + 1)²/2 + 2K(n/K + 1)² + K³·C_0·λ_2(n) for all n ≥ 1 and all whole numbers K ≥ 1.

Fix the balls, and ρ in (0, 1) such that the balls of radius ρ around e_1, e_2 lie in O_1, O_2. Coordinates of ℝ⁵ are (z_1, z_2, w) with w in ℝ³.

**Lemma 8.** Let 0 < k_0 < 1. There is a number M_0 = M_0(k_0, ρ) such that every configuration A ∪ B of at most n vectors with a = (1, a_2, p_a) for a in A, b = (b_1, 1, q_b) for b in B, and max|a_2|·max|b_1| ≤ k_0, has at most M_0·λ_2(n) faces {a, a′, b} in any edge-disjoint family. (The signs of a_2, b_1 and the vectors p_a, q_b are arbitrary.)

*Proof.* Rescaling: for t > 0 the map z_1 → t·z_1, followed by division of every a by t, changes a_2 to a_2/t and b_1 to t·b_1. With t = k_0/max|b_1|, or t = max(max|a_2|, 1) if all b_1 = 0, we may assume |b_1| ≤ k_0 and |a_2| ≤ 1. Cut [−k_0, k_0] into M_0 intervals of length 2k_0/M_0, and B into M_0 classes by the value of b_1. Fix one class and let c be the centre of its interval. For 0 < s, δ let G(z_1, z_2, w) = (z_1 − c·z_2, s·z_2, δ·w), which is invertible. Then G(a) = (1 − c·a_2, s·a_2, δ·p_a) with 1 − c·a_2 ≥ 1 − k_0 > 0. After division by it the second coordinate is at most s/(1 − k_0) in absolute value. For b in the class, G(b) = (b_1 − c, s, δ·q_b). After division by s the first coordinate is at most k_0/(M_0·s) in absolute value. Take s = (1 − k_0)ρ/2 and M_0 ≥ 2k_0/(sρ). Both numbers are then at most ρ/2, and M_0 depends only on k_0 and ρ. Take δ so small (it may depend on the configuration) that the last three coordinates have length at most ρ/4. So A goes into O_1 and the class into O_2. By F1 and F2 the faces of the family with b in this class number at most λ_2(n). Sum over the classes. ∎

**Lemma 9 (blocks).** Cut n different real numbers into K consecutive blocks I_1 < … < I_K of at most n/K + 1 numbers each (empty ones dropped). Let l_i be the length of the hull of I_i, and D_ij > 0 the distance between the hulls of I_i and I_j. Call a pair {i, j} *bad* if min(l_i, l_j) > D_ij, otherwise *good*.
(a) There are at most 2K bad pairs.
(b) Let i < j < k with all three pairs good. Then min(l_i, l(I_j ∪ I_k)) ≤ 5D_ij or min(l_k, l(I_i ∪ I_j)) ≤ 5D_jk, where l(·) is the length of the hull.

*Proof.* (a) Charge a bad pair to its shorter member. If {i, j} and {i, j′} with i < j < j′ were both charged to i, then D_ij′ ≥ l_j ≥ l_i > D_ij′, a contradiction. So i is charged at most once from the right and once from the left. (b) If l_i ≤ D_ij or l_k ≤ D_jk, we are done. Otherwise the goodness of {i, j} and {j, k} gives l_j ≤ D_ij and l_j ≤ D_jk. As {i, k} is good, by reflection we may assume l_i ≤ D_ik = D_ij + l_j + D_jk. If D_ij > D_jk, then l_i ≤ 3D_ij, the first alternative. If D_ij ≤ D_jk, then l_i ≤ 3D_jk and l(I_i ∪ I_j) = l_i + D_ij + l_j ≤ 5D_jk, the second alternative. ∎

**Lemma 10.** Let S ∪ Y be a configuration of vectors (t, 1, w), let the hulls of the t-values of S and of Y be disjoint at distance g > 0, and min(l(Y), l(S)) ≤ κg. Then a linear map and positive scalings bring it to the form of Lemma 8 with A = S, B = Y and k_0 = κ/(κ + 2). (For κ = 5 this is 5/7.)

*Proof.* Reflecting z_1 if necessary, let S be on the right of Y. If l(Y) ≤ κg, use z_1 → z_1 − m·z_2 with m the midpoint of the hull of Y. Now |t| ≤ l(Y)/2 on Y, so b = (t, 1, w). On S we have t ≥ g + l(Y)/2 > 0; divide by t: a = (1, 1/t, w/t). The product is at most (l(Y)/2)/(g + l(Y)/2) = l(Y)/(2g + l(Y)) ≤ κ/(κ + 2). If l(S) ≤ κg, use the midpoint of the hull of S. Now |t| ≤ l(S)/2 on S and t ≤ −(g + l(S)/2) < 0 on Y. Apply (z_1, z_2, w) → (z_2, −z_1, w). S becomes (1, −t, w), and Y becomes (1, |t|, w), which after division by |t| is (1/|t|, 1, w/|t|). The product has the same bound. ∎

**Proof of Theorem 12.** λ_2 ≤ L gives one direction. Let X be a configuration of n vectors and 𝒯 an edge-disjoint family of X. Let f be a linear function that is positive on X. Divide each vector by its value of f. No two vectors of X are parallel, so for a general linear function z the values t = z(x) are different, and z, f are independent. Take linear coordinates (z, f, w). The vectors are (t, 1, w). Cut X by t into K blocks. A pair of vectors lies in at most one member of 𝒯. So at most K(n/K + 1)²/2 members have two vectors in one block, and by Lemma 9(a) at most 2K(n/K + 1)² members have two vectors in the two blocks of a bad pair. Every other member has its vectors in three different blocks i < j < k with all pairs good. There are at most K³ such triples of blocks. Fix one. By Lemma 9(b) there is an end block Y (i or k) such that Lemma 10 with κ = 5 applies to Y and S = the union of the other two blocks. The members with one vector in each of the three blocks have two vectors in S and one in Y. By F2 they are faces of S ∪ Y. By Lemma 10, F1 and Lemma 8 with k_0 = 5/7 they number at most C_0·λ_2(n), C_0 = M_0(5/7, ρ). This proves (13). If λ_2(n) = o(n²), fix K and let n → ∞: the upper limit of L(n)/n² is at most 5/(2K). Then let K → ∞. ∎

So "for some balls" and "for all balls" are the same in (2C).

**Theorem 13 (ONE READER; not in Lean).** If λ_2(n) = O(n^(2−δ)) with 0 < δ ≤ 1, then L(n) = O(n^(2−δ/2)).

*Proof.* As before, with K blocks of nearly equal size, the members with two vectors in one block or in a bad pair number at most 5K(n/K + 1)²/2. Group the good triples by the end block Y given by Lemma 9(b) and by the side on which the other two blocks lie. Let g be the distance from Y to the middle block and S the union of the two other blocks. *Case l(Y) ≤ 5g.* One set serves all such triples with this Y and side: S′ = union of all blocks on that side at distance at least l(Y)/5 (and more than 0) from Y. Lemmas 10 and 8 apply to Y ∪ S′. This gives at most 2K·C_0·λ_2(n) members. *Case l(S) ≤ 5g.* Let 2^m ≤ g < 2^(m+1), m an integer, possibly negative, and let W be the union of the blocks on that side that lie entirely at distances in [2^m, 12·2^m) from Y. It contains both blocks of S, because S ends at distance at most 6g. The length of W is at most 11·2^m and its distance from Y at least 2^m, so Lemma 10 applies with κ = 11 and k_0 = 11/13. By F2 and Lemma 8 the members that belong to this window number at most M_0(11/13, ρ)·λ_2(|Y| + |W|). Each block lies in at most 4 such windows, because log_2 12 < 4. So at most 4K windows are not empty, and for one Y and side Σ_W (|Y| + |W|) ≤ 4K(n/K + 1) + 4n = 8n + 4K, and since 2 − δ ≥ 1, Σ_W (|Y| + |W|)^(2−δ) ≤ (8n + 4K)^(2−δ). There are at most 2K choices of Y and side. Altogether L(n) = O(n²/K + n + K + K·n^(2−δ)) for K ≤ n. Take K of order n^(δ/2). ∎

### 5.6 An equal form with tetrahedra

**Theorem 14 (TWO READERS; not in Lean; whole-number checks on ten shapes).** Let N_D be the number of tetrahedra of K without two opposite edges of degree ≥ D, and H_D the number of edges of degree ≥ D. On every triangulated 3-sphere

  T_D ≤ 2N_D and N_D ≤ 2T_D + 4H_D.

Hence N_D ≤ 2T_D′ + 24F/D′ for all D′ ≥ D, and L(n) = o(n²) if and only if N_D = o(V²) for every fixed D, over all shapes.

*Proof.* First inequality: in every tetrahedron T choose a pair of opposite edges, both of degree ≥ D if there is such a pair. A triangle of T contains exactly one edge of each pair of opposite edges. A triangle t counted in T_D lies in two tetrahedra, and in each of them it contains a chosen edge e of degree < D. So it gives two pairs (T, e) with T counted in N_D. A pair (T, e) is reached only from the two triangles of T at e, and each T counted in N_D has at most two such e. So 2T_D ≤ 2·2·N_D. Second inequality: call an edge long if its degree is ≥ D, otherwise short. Let T be counted in N_D: each of its three pairs of opposite edges has a short edge. Choosing one short edge from each pair gives the three edges of a triangle of T or the three edges at one corner of T (the 8 choices are the 4 triangles and the 4 corners). If it is a triangle, T contains a triangle counted in T_D, and there are at most 2T_D such T. Otherwise T = {i, a, b, c} with ia, ib, ic short and no triangle with three short edges, so ab, bc, ca are all long. The triangles with three long edges number at most 2H_D: around a corner a, those that contain a are edges of the planar link of a between long neighbours of a, at most 3 times the number of long edges at a; sum over a, where each triangle is counted three times. Each triangle lies in 2 tetrahedra, which gives at most 4H_D. For the consequence use N_D ≤ N_D′ and H_D′ ≤ 6F/D′, and Theorem 11. ∎

This is the same statement in other words, not a step towards it.

### 5.7 What is left

By Theorems 9 to 12 a proof of (2C) would finish the question for four variables: c\* = 1/8. (2C) is open.

The two-groups statement contains a *model problem*: three finite sets P, P′, B in ordinary 3-space, and the edges of the convex hull of (P + P′) ∪ B that run from a sum p + p′ to a point b, chosen so that no pair (p, p′), (p, b), (p′, b) is used twice. [Addendum 54](../n4-model-problem-and-plane-problem/README.md) states that there are always only o(n²) of these (three readers, all Claude; Lean has checked only that this follows from two published theorems, which are assumed there; the proof uses the grid theorem of [Addendum 53](../n4-grid-theorem/README.md), which is checked in Lean). This does not prove (2C). Two features of (2C) do not occur in the model problem:

- **Unequal ratios.** In the model problem the third point of every triangle has the same ratio between its first two coordinates, after scaling. In (2C) every third point may have its own ratio.
- **Bent walls.** In the model problem the groups lie exactly in hyperplanes. In (2C) they are only close to them, and how close is fixed before n grows. So one cannot pass to the exact case at the end.

Partial results on both are in section 10 of Addendum 54, many of them only if one direction is uphill for all triples; section 10.6 there lists what is open. We know no proof and no counterexample for (2C).

There is also the other way, from above: by section 4 a constant below 1/6 follows once it is shown that, for some fixed η > 0, no large shape with at most 12ηV² missing edges can obey the sign rule of Theorem 7 with its at most 36ηV² exceptions. For shapes with **all** edges present a constant below 1/6 is the subject of [Addendum 51](../n4-all-edges-below-one-sixth/README.md). For all shapes nothing below 1/6 is proved.

## 6. What Lean covers

Lean 4.37.1 with Mathlib v4.37.1. The files use no `sorry`, no axiom of their own and no `native_decide`. The theorems depend only on the three standard axioms propext, Classical.choice and Quot.sound.

| Lean name | statement in words | hypotheses |
|---|---|---|
| `twelve_degree_le` | 12·\|degree\| ≤ 2n² − 7n | n ≥ 6 vectors of ℝ⁵ in an open half-space, any five independent (these are n points of ℝ⁴ in general position), all of them corners of their hull; the four images of each surface tetrahedron independent; the counting vector in no span of three of them |
| `cstar_le_sixth` | c\* ≤ 1/6 | none; c\* is the upper limit of (largest degree)/n² over such shapes |
| `cstar_bounds` | 1/8 ≤ c\* ≤ 1/6 | none |
| `le_cstar` | Theorem 2 | none |
| `shapeDegree_indep` | the signed count is the same at every general counting vector | as in the first row |
| `Surface.grid` | Theorem 9 | finite set of tetrahedra, every triangle in exactly two, planar links, E ≤ F + V, an orientation |
| `Surface.beta_le` | Theorem 10, as D·β ≤ 27D·T_D + 990F | the same without orientation, F ≤ E |
| `Surface.exists_edgeDisj`, `Surface.edgeDisj_card_le`, `lowTris_le` | Theorem 11 | finite closed surface of tetrahedra; the last for shapes |
| `bound_1`, `rowT`, `missing_le_three`, `sum_newE_le` (second set of files) | 12\|d\| ≤ 2V² − 7V − M; Theorem 4 (multiplied out); "at most three" in Lemma 4; I ≤ 3M | a shape with V ≥ 7 corners (V ≥ 6 for `rowT`) and a map, both in general position |
| `degree_le` | (12) | a shape and a map in general position |
| `lemma1`, `L_le_blocks`, `twoC_iff_lowstar`, `twoC_all` | Lemma 8 (in a form without coordinates), (13), Theorem 12, "some balls = all balls" | `lemma1`: two independent linear functions u, v with u > 0 on A, v > 0 on B, A and B disjoint, \|v(a)\|·\|u(b)\| ≤ k_0·u(a)·v(b); the others: none beyond the definitions |
| **`cstar_eq_of_twoC`** | **c\* = 1/8** | **(2C)**, as defined in 5.5, with neighbourhoods of e_1 and e_2 in place of balls |

The Lean proof of Theorem 1 follows section 2 in a form without topology and without areas. It states "at most four" in Lemma 4; "at most three" for V ≥ 7 is in `HoleNumbers.lean`, the sharper form in `Bounds.lean`, Theorem 4 in `RowT.lean`; these belong to the second set of files. It does not use the published bound 3/16.

**On paper only:**

1. The signed count at a general vector is the topological degree (standard).
2. Every simplicial 4-polytope has the face pattern of one in general position, by a small movement of the corners (standard).
3. Bihan's passage from systems of equations to maps.
4. Theorem 3, Theorems 5 to 8, Theorem 13 and Theorem 14.
5. (2C) itself, which is open.

No human has yet read the Lean definitions (about 60 lines) to confirm that they say what is meant.

## 7. What is quoted

- F. Bihan, *Topological degree of sparse polynomial maps*, arXiv:2610.29808 (2026): Lemma 3.1, Theorem A and Theorem C, for the passage from equations to maps. Not needed for the statements about shapes and maps.
- Laughing Bear, *The linking number of a geodesic polygon with the antipode of another, and the maximal topological degree on cyclic 4-polytopes*, hexagon:2612.06868v1 (2026): Theorem 6.1 and Proposition 3.2, the two-polygon bound, used in Lemma 7. It is also in Lean, folder [lean-two-polygons](../lean-two-polygons/README.md).
- Standard facts: Euler's relation; a planar graph on h points has at most 3h edges; Carathéodory's theorem; Gale's evenness condition for cyclic polytopes; the degree of a map as a signed count.

## 8. Credit

- **F. Bihan** asked the question (arXiv 2610.29808 and *Descartes' rule of signs for the topological degree*, arXiv 2611.34336). The passage from systems of equations to maps is his. His general bound is that the degree is below half the number of facets, which here is about V²/4.
- **M. A. Perles** (unpublished): if all edges are present, removing a corner and closing the hole leaves a filling without inner edges, so the link of every corner is a stacked sphere. This is a step of section 2 in the case M = 0. It appears with **A. Altshuler and L. Steinberg**, *Neighborly 4-polytopes with 9 vertices*, J. Combin. Theory Ser. A 15 (1973), 270–287. **B. Bagchi and B. Datta**, *On polytopal upper bound spheres*, Mathematika 59 (2013), 493–496, prove it in every even dimension. **I. Novik and H. Zheng**, *Missing faces of neighborly and nearly neighborly polytopes and spheres*, arXiv:2505.20699 (2025), give a short proof (Lemma 4.1) and treat one missing edge (Remark 4.5).
- **A. Hattori and M. Masuda**, *Theory of multi-fans*, Osaka J. Math. 40 (2003), 1–68, arXiv math/0106229: the identities of Lemma 3 (Σ_v w_v = 4d + A_1, and that A_1 does not depend on u and equals A_3) are equation (3.1) and Corollary 3.2 there. The inequalities of Lemma 3, the hole at a corner (Lemmas 1 and 2) and the bounds are not in that paper.
- **C. W. Lee**, *Winding numbers and the generalized lower-bound conjecture* (DIMACS Ser. 6, 1991, doi 10.1090/dimacs/006/13): a related use of winding numbers for face numbers. We have not read this paper; we know it from its zbMATH review and from a thesis.
- **E. Nevo, F. Santos and S. Wilson**, *Many triangulated odd-dimensional spheres*, Math. Ann. 364 (2016), 737–762, doi 10.1007/s00208-015-1232-x: shapes with order n^(3/2) edges in exactly three tetrahedra, and with them the order n^(3/2) as a lower bound for L(n); spheres that are not convex with order n².
- **G. Kalai and G. M. Ziegler** asked how many triangles n points of 3-space can span if any two share at most one corner. **G. Károlyi and J. Solymosi**, *Almost disjoint triangles in 3-space*, Discrete Comput. Geom. 28 (2002), 577–583, have order n^(3/2) such triangles. **I. Pak**, *Quadratically many almost disjoint triangles in three dimensions*, hexagon:2612.06757 (23 December 2026), has order n². The triangles counted by L(n) are the convex case of this. Pak's result does not decide it. It shows that a proof of (2C) has to use convexity in 4-space.

## 9. Literature

- **The bound 1/6 (Theorem 1).** We found no earlier source for it, nor for any bound below 3/16 for all shapes. We also found no earlier source for the count of a map over the filled hole, for w ≤ (p + i − 1)/3 or for the count of missing edges in Lemma 4. Searched in December 2026: alphaXiv, SciSpace, OpenAlex (citations), Crossref, the web. **Not searched: MathSciNet, Google Scholar and X. In zbMATH only the review of Lee's paper was read.** arXiv was searched through these services, not directly. Preprints of the last weeks may be missing.
- **The statement L(n) = o(n²).** We found no earlier source that proves or refutes it. Searched: SciSpace, alphaXiv, the web and G. Kalai's blog. **Not searched: MathSciNet, zbMATH, Google Scholar and X.**
- **Theorems 3 to 14.** No literature search has been made for these statements, apart from the statement L(n) = o(n²) above.

## 10. What is not claimed

- No proof that c\* = 1/8, and no proof of (2C) or of L(n) = o(n²).
- No constant below 1/6 for all shapes.
- That (2C) false would give c\* > 1/8 is not claimed. Only one direction is proved.
- Theorem 6 does not bound c\*. Theorem 7 does not show that shapes near 1/6 exist or do not exist.
- Theorem 1 and everything in sections 3 and 4 is for convex shapes. It is not claimed for other triangulated 3-spheres.
- The equality of the signed count with the topological degree, and general position, are quoted, not checked in Lean.

## 11. Checks

*Reading of this text.* Reader B540 compared this write-up with its source pages and derived the parts again that nobody had read before. No theorem fell. The repairs are worked in; the repaired sentences and their proofs were then read by one more fresh reader (B560: no theorem fell); the small repairs of that reading, and lines on later Lean checks, have been read again only by the session that put them in. B562 then read the shorter version of this text that was published first on 26 December (commit a077a61 of this repository); its repairs are worked in here too.

All readers are Claude sessions that did not write the text they read. Codes such as B184 or S8 are only names of these sessions.

| statement | reader | what was done |
|---|---|---|
| Theorem 1, sharper form, Theorem 4 | B184 | every step derived again; own exact program: 3,000 shapes, 56,726 maps, no failure. B184 also found Theorem 4, separately from the author. The page had only a short reason for Theorem 4; the full proof printed here was derived again by B540, with an own exact program (13,958 maps, V = 6 to 9). S8 (a further reader) derived both statements again, and both are in Lean (rebuilt by S14) |
| Theorems 3, 4 and 8 | B193 | derived again; exact tests on 1,170 maps |
| Theorem 2 and the Lean files of the chain | B185 | read every definition, rebuilt the 18 files of the first part from source, own tests |
| Lean files for Theorem 1 | B194 | rebuilt from source and replayed with Lean's separate checker; statements match |
| Theorems 5 to 7, Lemma 5 | B188 | derived again; own program: 2,200 random shapes with 6 to 16 corners, about 26,000 maps, special maps up to 33 corners. Lemma 5 was found by this reader and derived again by the author's session |
| Theorem 9, Theorem 10 | B127 | derived again, constants fixed, repairs of the writing worked in; own programs on 25 pairs of a complex and a map and 60 chains of sewn shapes |
| Theorem 11 | B129 | read and confirmed; derived again in the audit |
| Theorem 12 | found in B148, clean proof and check B150 | exact test of the block argument from beginning to end on seven test cases with 60 to 164 vectors |
| Theorem 13 | B152, B540 | read and confirmed; the longer form printed here derived again by B540, block and window counts tested exactly on 138,356 triples of blocks |
| Theorem 14 | B380, B423 | derived again; the shorter consequence by B423, read by B429; whole-number counts on ten shapes with 12 to 48 corners |
| Theorems 9 to 12 | audit of 2026-12-24 | derived again step by step by hand |

Author-side exact tests: (T1), (T2) and D ≥ 0 on 200 maps of 25 shapes with 9 corners; Theorem 5 and 6 by a second program on 3,120 maps of random shapes with 8 to 10 corners, averaged over all subsets of each size from 6 on; Lemma 5 and Theorem 8 on 60 shapes with 8 corners and all their subsets of 5 to 8 corners. Tests are evidence for correct bookkeeping, not a proof, and at these sizes the bounds are far from sharp.

All readers, and the programs, are Claude's. No human has read any of this.

## 12. Files

- Lean: [../lean-n4-all-shapes/](../lean-n4-all-shapes/README.md), folder `LeanShapes/`. First set (files `Defs` to `Sixth`: 1/8 ≤ c\* ≤ 1/6, and (2C) ⇒ c\* = 1/8) and second set (Theorem 4 and the sharper bound; its files are listed there). Checksums of these files: `LEAN-FILES.sha256` (check with `sha256sum -c LEAN-FILES.sha256` in this folder).
- `code/first-proof/`: the programs that tested the first form of Theorems 1, 3 and 4.
- `code/average-and-rule/`: programs for the sections that quote B188 (`check_identity.py`, `check_average.py`, `check_rule.py`, `fragile.py`, and searches with small pieces) with their outputs.
- Readers: [../reviews-addenda-50-55/](../reviews-addenda-50-55/README.md). The readers of the older results (Theorems 9 to 13; B127, B129, B148, B150, B152) left no file of their own that is included here; what they found is said in the table above.
- `SHA256SUMS`.
