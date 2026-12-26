# Smaller theorems on degrees, edges and corners (Addendum 55, part 1)

> **Status.** Written on 25 December 2026 and revised on 26 December. It was read by sessions of Claude that did not write it, and their repairs are worked in; the last small repairs, and the lines on later Lean checks, have been read again only by the session that put them in (section 17).
>
> **Who did this and who checked it.** The statements, proofs, programs and reviews are the work of Claude (Anthropic), working with Laughing Bear. All readers were Claude too. No human has checked this work, and it is not peer-reviewed.
>
> **Lean.** Checked in Lean 4, in general position: the nine bounds of Theorem 1.1 and Corollary 1.2, the six inequalities behind them (Proposition 1.8), Propositions 1.9 and 1.11, Corollary 1.10 without the statement on min(p,q), and, for shapes with all edges present only, the bound (12) of Theorem 2.1. Apart from the row (Fc) for such shapes, nothing else in this part is checked in Lean (section 16).

## Plain-language summary

**The question.** Take a convex shape in 4-dimensional space whose surface is made of tetrahedra, with V corners. Send every corner to a point of 4-space and extend over the tetrahedra. How often can the image of the surface wrap around the origin, compared with V²? The best constant is known to lie between 1/8 and 1/6. This part collects smaller results that were found on the way. None of them changes these two numbers.

**What was shown.**
1. The number of wraps is bounded in terms of simple counts of the shape: how many pairs of corners are not joined, and how many edges lie in 3, 4 or 6 tetrahedra or in an odd number of them. A shape near 1/6 must have almost all pairs joined, at least about V²/6 edges in exactly 3 tetrahedra, and almost no edges in 4 or 6.
2. There are exact formulas for what happens when one corner is taken away, and an exact formula at every single corner.
3. Three of these counts alone cannot go below 1/6: there are surfaces, not known to be convex, that have almost all pairs joined, about V²/6 edges in exactly 3 tetrahedra and about V²/3 edges of odd degree at once. (They also have about V²/6 edges in exactly 6 tetrahedra, which a convex shape near 1/6 cannot have.)
4. For shapes in which all pairs are joined, two ways of attacking the constant 1/8 turned out to be the same problem in other words: "some corner can always be removed cheaply" and "almost all edges lie in exactly 4 tetrahedra".
5. Several families with explicit numbers: shapes with 7.5·V edges that do not lie in 4 tetrahedra, sewn shapes, covers of the 600-cell.

**What it does not say.** It does not give a constant below 1/6 for all shapes, and it does not prove 1/8 for all shapes with all pairs joined.

## 0. Setting and words

**Marks.** LEAN = proved in Lean 4. ONE READER, TWO READERS, THREE READERS = the proof was derived again by so many sessions of Claude that did not write it. EXACT = tested or computed by a program with whole numbers or fractions. SEARCH = found by a search, without a proof that nothing else exists.

**Shape.** P is a convex polytope in ℝ⁴ whose facets are tetrahedra. V, E, F are its numbers of corners, edges and tetrahedra, K is its surface, oriented as a 3-sphere. E = F + V. M = V(V−1)/2 − E is the number of *missing pairs*, pairs of corners that are not joined by an edge. "All edges present" means M = 0; then F = V(V−3)/2.

**Degree of an edge.** The number of tetrahedra that contain it, written k_e. E3, E4, E6 are the numbers of edges of degree 3, 4, 6. Odd and Even are the numbers of edges of odd and even degree.

**Map and degree.** A *vertex map* gives every corner v a vector C_v in ℝ⁴ and is extended linearly over each tetrahedron; 0 is not in the image of K. Its degree d is the number of times the image wraps around 0.

**General position.** The corners of P and the vectors C_v can be moved a little without changing K or d. So we assume: no five corners lie in one hyperplane, and any four of the C_v are linearly independent. A vector u is *general* if none of its coordinates in a basis of four of the C's is 0.

**Signs.** A tetrahedron t = (a,b,c,e) of K, written in its orientation, has the sign s_t = sign det(C_a,C_b,C_c,C_e). p and q are the numbers of positive and negative tetrahedra. For general u write u = Σ c_j C_j over the corners j of t. With a suitable orientation of ℝ⁴, d is the sum of s_t over the tetrahedra t with all c_j > 0, for every general u. A reflection of ℝ⁴ changes d to −d and exchanges p and q.

**Hole.** Q_v is the convex hull of the corners other than v. The *hole* N_v is the set of tetrahedra of the surface of Q_v that are not in K. An edge of Q_v that is not an edge of P is called an *extra edge at v*; i_v is the number of extra edges at v, I is the sum of all i_v.

## 1. Bounds for the degree by edge degrees

**Theorem 1.1 (ONE READER, who proved every step again; LEAN in general position).** For every P with V ≥ 7 and every vertex map:
- (1) 12|d| ≤ 2V² − 7V − M,
- (2) 64|d| ≤ 9V² − 39V + 18M + 10·E3,
- (3) 64|d| ≤ 9V² − 39V + 18M + 5·Odd,
- (4) 32|d| ≤ 5V² − 19V − 4M + Odd,
- (5) 144|d| ≤ 24V² − 84V − 12M − 5·E4,
- (6) 192|d| ≤ 32V² − 112V + 14M − 10·E4.

**Corollary 1.2 (without M; LEAN).**
- (7) 56|d| ≤ 9V² − 33V + 2·E3,
- (8) 416|d| ≤ 63V² − 249V + 19·Odd,
- (9) 432|d| ≤ 72V² − 252V − 19·E4.

*Proof of the corollary.* Add 18 times (1) and (2), divide by 5. Add 18 times (4) and 4 times (3), divide by 2. Add 7 times (5) and 6 times (6), divide by 5. ∎

The right sides do not contain p or q, so it is enough to prove Theorem 1.1 for d in place of |d| (reflect).

### 1.1 Removing one corner

**Counts.** E − F = V, because every triangle lies in two tetrahedra and the Euler number is 0. A triangulated 2-sphere with m corners has 2m − 4 triangles.

**The hole.** Let v be a corner with m_v neighbours. The other corners are still corners of Q_v, and its facets are tetrahedra. Every tetrahedron of K without v is a facet of Q_v, and every edge of P without v is an edge of Q_v. So Q_v has E − m_v + i_v edges and F − m_v + i_v + 1 facets. K has 2m_v − 4 tetrahedra at v. Hence

(a) |N_v| = m_v − 3 + i_v.

Let L_v be the link of v: the triangles x with v + x in K. Let x be in L_v. The second tetrahedron of K at x does not contain v, so it is a facet of Q_v; the other facet of Q_v at x is not in K. So x lies in exactly one tetrahedron of N_v. Conversely let x lie in exactly one tetrahedron of N_v. The other facet of Q_v at x is in K, and the second tetrahedron of K at x is not a facet of Q_v, so it contains v and x is in L_v. So the 2m_v − 4 triangles of L_v (the *border* triangles) lie in one tetrahedron of N_v each, and all other triangles of N_v lie in two (*inner* triangles). Their number is

(b) (4|N_v| − (2m_v − 4))/2 = m_v − 4 + 2i_v.

All corners of N_v are neighbours of v: if w is not a neighbour of v, all tetrahedra of K at w are facets of Q_v, and their link is a whole 2-sphere, so Q_v has no other facets at w. In particular both ends of an extra edge at v are neighbours of v.

**The fan at an edge.** Let vu be an edge of degree k and i_vu the number of extra edges at v that end in u. The tetrahedra of N_v at u form the *fan* of (v,u). In it a tetrahedron counts as a triangle whose three *sides* are its triangles that contain u. The link of u in Q_v has m_u − 1 + i_vu corners, so 2(m_u − 1 + i_vu) − 4 triangles, and 2m_u − 4 − k of them come from K. So the fan has

(c) k − 2 + 2i_vu triangles, k border sides, and (3(k − 2 + 2i_vu) − k)/2 = k − 3 + 3i_vu inner sides.

The sum of i_vu over u is 2i_v, and over all ordered pairs (v,u) it is 2I.

**Lemma 1.3. I ≤ 3M.** *Proof.* Every extra edge is a missing pair. Let ab be a missing pair; we show that ab is an extra edge at no more than three corners v. Project along the line ab to ℝ³; a and b go to one point o. The segment ab is an edge exactly if o is not in the convex hull of the images of the other corners, and the same holds after a corner v is removed. As ab is missing, o lies in that hull, so in the interior of a tetrahedron with corners x₁, …, x₄ among the images (Carathéodory and general position). If the removal of v makes ab an edge, v is one of these four. As V − 2 ≥ 5, there is a fifth image point y. The vectors o − x_j span ℝ³ with positive coefficients, so y − o is a combination with coefficients ≥ 0 of three of them, say of all but o − x_i. Then o is a convex combination of y and the three x_j with j ≠ i. So the removal of x_i does not make ab an edge. ∎

### 1.2 The hole seen from the map

Fix v. For T in N_v and a triangle x = (a,b,c) of T, in the orientation that T induces on it, the sign of (T,x) is sign det(C_v,C_a,C_b,C_c). If x is a border triangle, this is s_t for t = v + x, because T and t both induce on x the orientation opposite to that of the second tetrahedron at x. An inner triangle gets opposite orientations from its two tetrahedra. So

(d) an inner triangle is negative from exactly one of its two sides.

Let z(T) be the number of negative triangles of T, s(T) the number of its negative inner triangles, and c(T) = 1 if z = 0, c(T) = −1 if z = 4, c(T) = 0 otherwise. Let p_v, q_v be the numbers of positive and negative tetrahedra at v. The sum of s(T) over N_v is m_v − 4 + 2i_v; N_v has q_v negative border triangles; Σ q_v = 4q.

**Lemma 1.4.** Let x₀, …, x_n be vectors in ℝⁿ, any n of them independent, D_i = (−1)^i times the determinant of the others in their order, u a vector on no hyperplane spanned by n − 1 of them. Then the sum of sign(D_i) over the i for which u is in the cone of the x_j, j ≠ i, is 1 if all D_i > 0, −1 if all D_i < 0, and 0 otherwise.
*Proof.* By Cramer Σ D_i x_i = 0. Write u = Σ a_j x_j. All solutions are a + tD, t real. Let J be the set of t with a + tD ≥ 0, a closed interval, possibly empty or unbounded. Two coordinates never vanish together. So u is in the cone without x_i exactly if the t with a_i + tD_i = 0 is an end point of J, and each end point belongs to exactly one i. It is the lower end if D_i > 0, the upper one if D_i < 0. If all D_i > 0, J has only a lower end; if all are negative, only an upper end; otherwise J is empty or has one of each. ∎

**Lemma 1.5.** For general u let W_v(u) be the sum of s_t over the tetrahedra t at v for which c_j > 0 for all corners j ≠ v of t. Then W_v(u) is the sum of c(T) over N_v. It does not depend on u; call it w_v.
*Proof.* Work in the quotient of ℝ⁴ by the line of C_v. A tetrahedron t = v + x counts exactly if the image of u is in the cone of x. Add, over all T in N_v and all triangles x of T, the sign of (T,x) times [image of u in the cone of x]. Inner triangles cancel by (d), border triangles give W_v(u). For fixed T the signs of the four triangles are the signs of the D_i of Lemma 1.4 with n = 3 (up to one fixed sign, the orientation of the quotient). So T gives c(T). ∎

**Lemma 1.6.** 4d ≤ Σ w_v + q/2.
*Proof.* Let n(t) be the number of negative coordinates of u in t. The number of corners v of t for which all other coordinates are positive is 4 if n(t) = 0, 1 if n(t) = 1, else 0. So Σ W_v(u) = 4d + Σ{s_t : n(t) = 1}. For −u it is 4d + Σ{s_t : n(t) = 3}. Adding, 2Σ w_v = 8d + Σ{s_t : n(t) odd} ≥ 8d − q. ∎ (The identities in this proof are known: Hattori and Masuda 2003, see "Credit".)

**Lemma 1.7 (winding at an edge).** For e = vu let p_e, q_e be the numbers of positive and negative tetrahedra at e, x_j the number of triangles of the fan of (v,u) with exactly j negative sides, and w_e = x₀ − x₃. Then
(e) 2w_e = p_e − 1 + i_vu − (x₁ + x₃),
(f) 2w_e ≤ p_e − 1, and 2w_e ≤ p_e − 2 if p_e is even. So x₁ + x₃ ≥ i_vu, and ≥ i_vu + 1 if p_e is even.
*Proof.* By (c), (d): x₀ + x₁ + x₂ + x₃ = k − 2 + 2i_vu and x₁ + 2x₂ + 3x₃ = k − 3 + 3i_vu + q_e. Twice the first minus the second is (e). For (f) divide ℝ⁴ by the plane of C_v, C_u. By Lemma 1.4 with n = 2, w_e is the sum of s_t over the t at e for which the image u′ of u is in the open cone of the two other corners, for every general u. A cone of two independent vectors in a plane contains at most one of u′, −u′. So 2w_e is at most the number of positive t at e whose cone contains u′ or −u′. If p_e ≥ 1, choose u so that the cone of one given positive t contains neither. If p_e = 0 then q_e = k ≥ 3; choose u′ in the cone of a negative t: 2w_e ≤ −1. Parity gives the second part. ∎

### 1.3 Six inequalities

From (a), (b): Σ|N_v| = 2E − 3V + I. The number of negative inner triangles, counted from their negative side, is 2E − 4V + 2I in all holes. The number of negative border triangles is 4q.

**Proposition 1.8 (LEAN).**
- (S) 12d ≤ 4F + I − V − 5q/2.
- (T) 4d ≤ E − 2V + I + E3 + q/2.
- (Z) 4d ≤ E − 2V + I + Odd/2 + q/2.
- (O) 4d ≤ E − 2V + Odd/2 + 5q/2.
- (Fa) 12d ≤ 4F + I − V − E4 + 7q/2.
- (Fb) 12d ≤ 4F + 2I − V − E4 + 3q/2.

*Proof.* For T in N_v with s negative inner and z negative triangles let y, y1, x1 be the numbers of its corners at which an odd number of negative inner triangles meet, exactly one negative inner triangle meets, exactly one negative triangle meets. A corner lies on all triangles of T but the opposite one, so:

| s (for y, y1), z (for x1) | 0 | 1 | 2 | 3 | 4 |
|---|---|---|---|---|---|
| y | 0 | 3 | 2 | 1 | 4 |
| y1 | 0 | 3 | 2 | 0 | 0 |
| x1 | 0 | 3 | 2 | 0 | 0 |

Let x13 be the row y with z in place of s. We have c = 1 only for z = 0, c = −1 for z = 4, else 0; for s ≥ 1 this gives c ≤ 0, and c = −1 for s = 4. Case by case:

| | right side at 0, 1, 2, 3, 4 |
|---|---|
| (g) c ≤ 1 − z/3 | 1, 2/3, 1/3, 0, −1/3 |
| (h) c ≤ 1 − z/3 − x1/6 | 1, 1/6, 0, 0, −1/3 |
| (i) c ≤ 1 − s/3 − y1/6 | 1, 1/6, 0, 0, −1/3 |
| (j) c ≤ 1 − s/4 − y/4 | 1, 0, 0, 0, −1 |
| (k) c = 1 − z/4 − x13/4 | 1, 0, 0, 0, −1 |
| (l) c = 1 − z/2 + ([z = 3] − [z = 1])/2 | 1, 0, 0, 0, −1 |

*(S).* Sum (g) over N_v: w_v ≤ (m_v − 3 + i_v) − (m_v − 4 + 2i_v + q_v)/3 = (p_v + i_v − 1)/3, because p_v = 2m_v − 4 − q_v. Sum over v, use Lemma 1.6: 12d ≤ 4p + I − V + 3q/2 = 4F + I − V − 5q/2.

*(Fa).* Use (h). The extra term lowers the bound for 12d by half the sum of x1(T) over all holes, so it is enough that this sum is at least 2(E4 − 6q). At most 6q edges lie in a negative tetrahedron. Let e = vu have degree 4 and q_e = 0. Then x₁ + x₃ ≥ i_vu + 1 by Lemma 1.7. If x₁ = 0, the fan has at least 3i_vu + 3 negative sides; by (c), (d) it has 3i_vu + 1. So x₁ ≥ 1 in the fan of (v,u), and likewise in that of (u,v).

*(Fb).* Use (i): 3Σw_v ≤ 3(2E − 3V + I) − (2E − 4V + 2I) − ½Σy1 = 4E − 5V + I − ½Σy1. The fan of an edge of degree 4 with i_vu = 0 has two triangles and one inner side, so exactly one of its triangles has exactly one negative inner side. At most 2I ordered pairs have i_vu > 0. So Σy1 ≥ 2E4 − 2I. With Lemma 1.6 and 4E − 5V = 4F − V this is (Fb).

*(Z).* Use (j): Σw_v ≤ (2E − 3V + I) − (2E − 4V + 2I)/4 − ¼Σy. The fan of (v,u) has k − 3 + 3i_vu negative inner sides. If k and i_vu are even this is odd, so some triangle of the fan has an odd number of them. At most 2I pairs have i_vu odd. So Σy ≥ 2·Even − 2I, and Σw_v ≤ 3E/2 − 2V + I − Even/2 = E − 2V + I + Odd/2.

*(O).* Use (k). The sum of x13(T) over all holes is the sum of x₁ + x₃ over all ordered pairs (v,u), by Lemma 1.7 at least 2I + 2·#{e : p_e even}. If k_e is even and p_e odd, q_e is odd; this happens for at most 6q edges. So the sum is at least 2I + 2·Even − 12q, and Σw_v ≤ (2E − 3V + I) − (2E − 4V + 2I + 4q)/4 − (2I + 2·Even − 12q)/4 = E − 2V + Odd/2 + 2q.

*(T).* By (l), w_v ≤ |N_v| − (m_v − 4 + 2i_v + q_v)/2 + Z_v/2 = (m_v − 2 − q_v + Z_v)/2, Z_v = number of T in N_v with z = 3. *Claim:* Z_v ≤ l_v + 2i_v − 2 + q_v, l_v = number of edges of degree 3 at v. Then Σw_v ≤ Σ(m_v − 4 + l_v + 2i_v)/2 = E − 2V + E3 + I, and Lemma 1.6 gives (T).
*Proof of the claim.* Let n_j be the number of T in N_v with j inner triangles. By (a), (b), Σ(j − 2)n_j = 2(m_v − 4 + 2i_v) − 2(m_v − 3 + i_v) = 2i_v − 2, so n₃ + 2n₄ = n₁ + 2n₀ + 2i_v − 2. If z(T) = 3 and T has at most two inner triangles, it has a negative border triangle, which lies in no other tetrahedron of N_v. So Z_v ≤ n₃ + n₄ + q_v ≤ n₁ + 2n₀ + 2i_v − 2 + q_v. It remains to see n₁ + 2n₀ ≤ l_v. If T has exactly one inner triangle, let u be the opposite corner. The three triangles of T at u are border triangles, so they belong to three tetrahedra of K at vu that close up around vu: vu has degree 3. Different T give different u. If T has no inner triangle, its four triangles are all of L_v, v has only the four corners of T as neighbours, N_v = {T}, and v has four edges, all of degree 3. ∎

### 1.4 Proof of Theorem 1.1

Insert F = E − V, E = V(V−1)/2 − M and I ≤ 3M.

| bound | sum of rows | before inserting |
|---|---|---|
| (1) | (S) | 12d ≤ 4E − 5V + I |
| (2) | (S) + 5(T) | 32d ≤ 9E − 15V + 6I + 5·E3 |
| (3) | (S) + 5(Z) | 32d ≤ 9E − 15V + 6I + (5/2)Odd |
| (4) | (S) + (O) | 16d ≤ 5E − 7V + I + Odd/2 |
| (5) | 7(S) + 5(Fa) | 144d ≤ 48E − 60V + 12I − 5·E4 |
| (6) | 3(S) + 5(Fb) | 96d ≤ 32E − 40V + 13I − 5·E4 |

q cancels in all rows but the first, where it has the factor −5/2. ∎

**Proposition 1.9 (these are the best sums; LEAN).** For given V, M, E3, E4, Odd let B be the smallest of the six right sides of Theorem 1.1, each divided by its left factor. Then B is the largest real d for which the six inequalities of Proposition 1.8 can hold with some I and q, 0 ≤ I ≤ 3M, q ≥ 0.
*Proof.* d ≤ B was just shown. Conversely put I = 3M and solve each row for d. Row (S) falls when q grows, the other five grow. Let q_j be the q at which (S) and row j agree; the height there is the bound of Theorem 1.1 that comes from this pair. If all q_j ≤ 0, take q = 0: bound (1) is allowed. Otherwise take the largest q_j: there every other row is at least as high as (S), and row j agrees with it, so this bound is allowed. ∎ So a better constant needs another inequality.

**Corollary 1.10 (near 1/6; LEAN except the part on min(p,q)).** Let δ ≥ 0 and |d| ≥ (1/6 − δ)V². Then M ≤ 12δV², min(p,q) ≤ (24/5)δV², E3 ≥ (1/6 − 28δ)V², Odd ≥ (1/3 − (416/19)δ)V², E4 ≤ (432/19)δV². *Proof.* (1); (S) for the map or its mirror image together with (1); then (7), (8), (9). ∎

**Leading constants.** Let c be the upper limit of |d|/V² along a sequence of shapes with V → ∞. If Odd = o(V²), c ≤ 63/416, and c ≤ 9/64 if also M = o(V²). If E3 = o(V²), c ≤ 9/56, and c ≤ 9/64 if also M = o(V²). If Odd = o(V²) and min(p,q) = o(V²), c ≤ 1/8, and 1/8 is reached (cyclic shapes).

**Proposition 1.11 (closed 3-manifolds; ONE READER, LEAN).** Let K be a closed oriented triangulated 3-manifold with V corners, E edges, M missing pairs, and let a vertex map to ℝ⁴ avoid 0. For d ≥ 0: 8d ≤ 2E − 4V + Odd + 5q = V² − 5V − 2M + Odd + 5q.
*Proof.* Let m = m(t) be the number of positive coordinates of u in t, and W_e(u) the sum of s_t over the t at e in which the two coordinates outside e are positive. Then ΣW_v(u) = Σ s_t·C(m,3) and ΣW_e(u) = Σ s_t·C(m,2). For m = 0, …, 4: C(m,3) − C(m,2) + m − 1 = [m = 4] − [m = 0]. Multiply by s_t and sum: the right side gives d − d = 0. Add the results for u and −u: Σ_v(W_v(u) + W_v(−u)) = Σ_e(W_e(u) + W_e(−u)) − 2(p − q). The left side is at least 8d − q, as in Lemma 1.6. The link of e is a closed polygon, so W_e(u) + W_e(−u) ≤ p_e − 1, or p_e − 2 if p_e is even, as in Lemma 1.7. Σp_e = 6p, and at least Even − 6q of the p_e are even. So 8d ≤ 6p − E − Even + 6q − 2(p − q) + q = 4F + 5q − E − Even, and F = E − V. ∎ (The sums ΣW_v(u) and ΣW_e(u) are those of Hattori and Masuda, see "Credit".)

## 2. Edges of degree 6

**Theorem 2.1 (ONE READER; LEAN only for (12), that is, for shapes with all edges present).** For V ≥ 7 and every vertex map:
- (10) 192|d| ≤ 32V² − 112V + 29M − 10·E4 − 5·E6,
- (11) 1296|d| ≤ 216V² − 756V − 53·E4 − 12·E6,
- (12) if M = 0: 192|d| ≤ 32V² − 112V − 10·E4 − 5·E6.

**Corollary 2.2.** If |d| ≥ (1/6 − δ)V², then E6 ≤ 108δV², and E6 ≤ (192/5)δV² if M = 0. (Insert in (11), (12).)

**Setting.** For an edge vu let D_v(u) be the set of the triangles T − u, T in the fan of (v,u). An inner side uxy, or the pair xy, is a *diagonal* of D_v(u). j(T) is the number of negative inner sides of T. R is the hull of the corners other than u, v. A facet of R is *visible* from a point if the point and R lie on different sides of it. W is the set of facets of R visible from u and from v. Boundaries of sets of tetrahedra are taken mod 2.

**Lemma 2.3.** (a) The facets of R that are not facets of Q_v are the tetrahedra of N_u without v, and W; no tetrahedron belongs to both. (b) The boundary of W is the mod 2 sum of D_v(u) and D_u(v). (c) Let xy be an edge of a tetrahedron of W. Then x, y lie in a common triangle of D_v(u) or of D_u(v), or xy is an edge neither of Q_v nor of Q_u.
*Proof.* (a) The facets of R that are not facets of Q_v are those visible from u. A facet of R is a facet of Q_u exactly if it is not visible from v, and every facet of Q_u without v is a facet of R. So those visible from u and not from v are the tetrahedra of N_u without v.
(b) Let A be the set of triangles without v of the link of u in K, G the set of the triangles vxy with xy an edge of the link polygon of vu. The boundary of N_u is A + G. The tetrahedra of N_u at v are v + x, x in D_u(v), with boundary D_u(v) + G, so those without v have boundary A + D_u(v). The boundary of the hole of u in Q_v is the link of u in Q_v, which is A + D_v(u). Use (a).
(c) If all facets of R at xy were visible from u, xy would not be an edge of Q_v; the same for v and Q_u. So if xy is an edge of Q_v or Q_u, some facet of R at xy is not in W. The facets at xy form a circle with one in W and one not, so some triangle xyz lies in exactly one tetrahedron of W. By (b) it is in D_v(u) or D_u(v). ∎

**Lemma 2.4.** A common diagonal xy of D_v(u) and D_u(v) is a missing pair of P.
*Proof.* Suppose xy is an edge of P. Look along the line xy: the other corners span rays of a pointed cone in 3-space, and xyz is a triangle of P exactly if the ray of z is extreme. The triangle uxy lies in two tetrahedra of N_v, so both facets of Q_v at uxy are not in K, so uxy is not a triangle of K. So the ray of u is not extreme for P, but it is after v is removed. Hence the ray of v is extreme for P (removing a ray that is not extreme changes nothing), and vxy is a triangle of K. By the same argument with u and v exchanged it is not. Contradiction. ∎

**Proposition 2.5 (all edges present).** Let M = 0 and vu an edge of degree k. Then D_v(u) and D_u(v) are triangulations of the link polygon of vu without common diagonal, |W| = k − 3, and for k > 3 their union is a 2-sphere that bounds the ball W, whose k − 3 tetrahedra are glued one after the other along triangles.
*Proof.* The link of u in Q_v is a 2-sphere. The tetrahedra of K at u without v give a disc bounded by the link polygon. The fan gives the rest, a disc D_v(u) with the same border and, as i_vu = 0, without inner corners. By Lemma 2.4 there is no common diagonal. For k = 3 both are the same triangle and W is empty by Lemma 2.3(c). For k > 3 the union S of the two discs is a 2-sphere with k corners and 3k − 6 edges in the 3-sphere of the facets of R. By Alexander's theorem it bounds two balls, and W is one of them. By Lemma 2.3(c) all edges and corners of W lie on S. With f triangles and t tetrahedra: k − (3k − 6) + f − t = 1 and 4t = 2f − (2k − 4), so t = k − 3. If t > 1 there is an inner triangle; its border lies on S, so it cuts W into two smaller balls of the same kind. Induction. ∎

**Lemma 2.6.** Let vu be an edge of degree 6 with i_vu = i_uv = 0. Then (i) one of its two fans contains a T with j(T) = 1, or (ii) there is a missing pair xy of P that is an edge of R, and it is an edge of both Q_u and Q_v or of neither.
*Proof.* D_v(u) is a triangulation of the hexagon 1…6 with 4 triangles and 3 diagonals. By (d) the j(T) add up to 3. Suppose no j(T) is 1. Then one T has j = 3 and the others 0, so D_v(u) consists of 135 or 246 and three ears. Suppose the same for D_u(v). If both have the middle triangle 135, then 13 is a common diagonal, a missing pair by Lemma 2.4, and an edge of Q_v, Q_u and R: (ii). If the middle triangles differ, the two triangulations have no common triangle, so W is not empty. The pairs that lie in a common triangle are the 12 edges of an octahedron, all pairs but 14, 25, 36. Let T be in W. If T has a corner z outside 1…6, each edge of T at z lies in no triangle of either set. Otherwise T contains an opposite pair of the octahedron. In both cases T has an edge xy in no triangle of either set. By Lemma 2.3(c) xy is an edge neither of Q_v nor of Q_u, hence not of P, but of R: (ii). ∎

If all edges are present, (ii) cannot happen.

**Lemma 2.7.** Let V ≥ 8, ab a missing pair, c the number of corners v for which ab is an edge of Q_v (*critical* corners), and j_ab the number of pairs {u,v} for which ab is an edge of the hull of the corners other than u, v, and either both or none of u, v are critical. Then c ≤ 3 and

| c | 0 | 1 | 2 | 3 |
|---|---|---|---|---|
| j_ab ≤ (V ≥ 9) | 6 | 3 | 2 | 3 |
| j_ab ≤ (V = 8) | 9 | 5 | 3 | 3 |

*Proof.* Project along ab as in Lemma 1.3; let y₁, …, y_n, n = V − 2, be the images of the other corners, with the image of a and b as origin. After removal of a set of corners ab is an edge exactly if 0 is not in the hull of the remaining y_j. Let D be the set of all t with t_j ≥ 0, Σt_j = 1, Σt_j y_j = 0. As ab is missing, D is a polytope of dimension n − 4. At a corner of D exactly four t_j are positive. So D is simple, and each nonempty D_j = {t_j = 0} is a facet, different for different j. The corner of y_j is critical exactly if D_j is empty. So D has n − c facets and c ≤ 3. A pair of corners that are not critical is counted in j_ab exactly if their facets are disjoint. For V ≥ 9 the dimension m = n − 4 is at least 3; the dual of D is simplicial with m + 4 − c corners and, by the lower bound theorem (Barnette), has at least m(m + 4 − c) − m(m + 1)/2 edges. So at most (4 − c)(3 − c)/2 pairs are not joined. All c(c − 1)/2 pairs of critical corners count too. The sums are 6, 3, 2, 3. For V = 8, D is a polygon with 6 − c sides; it has 9, 5, 2, 0 pairs of disjoint sides, with the critical pairs 9, 5, 3, 3. ∎

**Proof of Theorem 2.1.** Let J be the number of edges of degree 6 with i_vu = i_uv = 0 for which (i) of Lemma 2.6 fails. Then

(Fc) 12d ≤ 4F + 2I + J/2 − V − E4 − E6/2 + 3q/2.

Indeed by (i) of section 1.3, 12d ≤ 4F + I − V + 3q/2 − ½Σy1, and Σy1 counts the T with j(T) = 1 over the fans of all ordered pairs. An edge of degree 4 gives one in each of its two fans if there is no extra edge there; an edge of degree 6 with i_vu = i_uv = 0 gives at least one in its two fans together, unless it is one of the J edges. At most 2I ordered pairs have i_vu > 0, and each spoils at most one count. So Σy1 ≥ 2E4 + E6 − 2I − J.

*(12).* I = J = 0. 3(S) + 5(Fc): 96d ≤ 8(4F − V) − 5E4 − (5/2)E6 with 4F − V = 2V² − 7V.

*(10).* An edge of degree 6 has six link corners, so for V = 7 there is none. Let V ≥ 8. By Lemma 2.6 every edge counted in J gives a pair counted in some j_ab, so J ≤ Σj_ab and I = Σc_ab over the missing pairs. 3(S) + 5(Fc): 96d ≤ 32E − 40V + 13I + (5/2)J − 5E4 − (5/2)E6. By Lemma 2.7, 13c + (5/2)j_ab ≤ 22.5, 25.5, 33.5, 46.5 for c = 0, 1, 2, 3 (for V = 8 the value 9 at c = 0 gives 22.5). So 13I + (5/2)J ≤ 46.5M; insert E.

*(11).* 55(S) + 29(Fa) + 24(Fc): q cancels, and 1296d ≤ 108(4E − 5V) + 132I + 12J − 53E4 − 12E6. By Lemma 2.7, 132c + 12j_ab ≤ 108, 192, 300, 432, which is at most 432 per missing pair and cancels the −432M in 432E. ∎

## 3. Exact identities

They hold for every shape and vertex map in general position (V ≥ 6), with every sign of d. (TWO READERS unless said otherwise; not in Lean, except that a summed form of (I1) occurs there; EXACT tests, section 17.)

Orientation rule for faces: if the five corners x₀, …, x₄ are positively oriented, the face without x_k carries the sign (−1)^k against the order of the other four. For five corners X let λ_x(X) be the sign of the tetrahedron X − x in the boundary of the simplex X. X is *odd* or *even* by the number of its positive λ. g(X) = 1 if all five are positive, −1 if none is, else 0. By Lemma 1.4 this is the degree on the boundary of X.

**(I1)** Σ w_e − Σ w_v = p − q.
**(I2)** For every corner w: d = Σ s_t over the tetrahedra t of K without w for which t + w is *positively spanning* (0 is a combination of the five vectors with positive coefficients); and d = w_w + Σ s_t over the t without w whose cone contains C_w.
**(I3)** V·d = Σ g(X)k(X) over all sets X of five corners, k(X) = number of facets of the simplex X that are tetrahedra of K.
**(I4)** d(P) − d(Q_v) = Σ g(v + T) over T in N_v.
**(I5)** If two edges ab, ac of a triangle abc of K have degree 3, then a has exactly four neighbours. So if all edges are present and V ≥ 6, no triangle has two edges of degree 3, and 3·E3 ≤ 2F.

*Proofs.* Let A_n be the sum of s_t over the t in which u has exactly n negative coordinates. (I1): A₀ = d, Σw_v = 4A₀ + A₁, Σw_e = 6A₀ + 3A₁ + A₂; with −u, Σw_v = 4A₄ + A₃ and A₄ = d. So A₃ = A₁ and p − q = 2d + 2A₁ + A₂. Subtract. (All but the last step is known: Hattori and Masuda 2003.) (I2): take a general u near −C_w. For t at w the coordinate at w is near −1, so t does not count. For t without w all coordinates of −C_w are positive exactly if t + w is positively spanning. Then take u near C_w: the t at w give w_w. (I3): sum the first formula over w; t has the same orientation in K and in the boundary of the simplex t + w, so s_t = g(X). (I4): the simplices v + T fill the part of P outside Q_v, so the boundary of P minus that of Q_v is the sum of their boundaries. (I5): let abcx, abcy be the tetrahedra at abc. The link of ab is the triangle c,x,y, that of ac is b,x,y. So abcx, abcy, abxy, acxy are in K and close the link of a. For the count: each edge of degree 3 lies in three triangles, each of the 2F triangles has at most one. ∎ (Without "all edges present" the last part of (I5) is false: stacked shapes.)

**The number D.** By (I1)'s proof A₁ = Σw_v − 4d does not depend on u (known, same source). Put D = A₁ + q/2. It is half the number of positive t with an odd number of negative coordinates plus half the number of negative t with an even number, so D ≥ 0.

**Proposition 3.1 (one corner less; TWO READERS).** For V ≥ 6 and every v: 2D(P) − 2D(Q_v) = 1 − i_v + even_v, even_v = number of T in N_v for which v + T is even.
*Proof.* For one simplex X with j positive λ, A₁ of its boundary is h = 1 for j ≥ 4, −1 for j ≤ 1, 0 for j = 2, 3 (count the x for which the four other λ are equal: 5, 1, 0, 0, −1, −5; this is 4g + A₁). The boundary of P minus that of Q_v is the sum of the boundaries of the v + T, and T is negative on Q_v exactly if λ_v(v + T) > 0. So 2D(P) − 2D(Q_v) = Σ(2h(v+T) − [λ_v > 0]) + q_v. Let a be the number of positive λ_x with x in T. In all ten cases 2h − [λ_v > 0] = (a − 3) + [v + T even]: for λ_v > 0 the left side is 1, 1, −1, −1, −3 at a = 4, 3, 2, 1, 0; for λ_v < 0 it is 2, 0, 0, −2, −2. As 4 − a is the number of negative triangles of T seen from C_v, (a) and (b) give Σ(a − 3) = 1 − i_v − q_v. ∎

**Proposition 3.2 (any triangulation; TWO READERS).** Let Tr be a triangulation of P without added corners, e′ the number of its inner edges, even(Tr) the number of its even simplices. Then d = Σ g(X) over Tr, the number of simplices is E − 3V + 6 + 2e′, and 2D(P) = V − 3 − e′ + even(Tr).
*Proof.* Orient all simplices like the space. The sum of their boundaries is K, since an inner tetrahedron appears twice with opposite orientations. So the g add up to d and the A₁ to A₁(K). An inner tetrahedron is negative in exactly one of its two simplices, so ΣD(boundary of X) = D(P) + f/2, f = number of inner tetrahedra. For one simplex D = 1 + [X even]/2. With f₄ simplices: f₄ + even(Tr)/2 = D(P) + f/2 and 5f₄ = 2f + F, so 2D(P) = (F − f₄)/2 + even(Tr). The link of an inner edge is a 2-sphere, that of a border edge a disc; adding Euler numbers over all edges, 3f₂ − 6f₃ + 10f₄ = 2e′ + E. With V − (E + e′) + f₂ − f₃ + f₄ = 1, 2f₃ = 5f₄ + F, F = E − V: f₄ = E − 3V + 6 + 2e′. Insert. ∎

**Corollary 3.3.** (i) If all edges are present, every triangulation of P without added corners has the same number 2D(P) − V + 3 of even simplices; so D ≥ (V − 3)/2, with equality exactly if all sets of five corners are odd. (ii) For every corner w with m_w neighbours the number of t without w for which w + t is even is 2D(P) + 2 − m_w. (iii) Let m be the largest m_w. In all bounds (1) to (12) |d| may be replaced by |d| + (m − 2)/8.
*Proof.* (i) e′ = 0; any five corners are a simplex of some triangulation (start with them, add the others one by one). (ii) Triangulate from w; e′ = V − 1 − m_w. (iii) By (ii) D ≥ (m − 2)/2, and the same for the mirror image. All rows use the degree only through Lemma 1.6; in fact 4d = Σw_v + q/2 − D, so they hold with 4d + (m − 2)/2 in place of 4d. ∎ (The leading constants do not change.)

**Proposition 3.4 (exact gap).** 12d = 2V² − 7V − 4M + I − (5/2)q − 3D − Σ def(T) over all pairs (v,T), T in N_v, where def = 2, 0, 1, 2, 0 for a = 0, 1, 2, 3, 4 (a as in 3.1).
*Proof.* def = a − 1 − 3c with c as in section 1.2. Σa = 4(2E − 3V + I) − (2E − 4V + 2I + 4q), the number of pairs is 2E − 3V + I, Σc = Σw_v = 4d + A₁. So 3(4d + A₁) = 4E − 5V + I − 4q − Σdef. Insert A₁ = D − q/2 and E. ∎

**Theorem 3.5 (cyclic maps; TWO READERS).** Let V ≥ 6, t₁ < … < t_V real, corner i the point (t_i, t_i², t_i³, t_i⁴) and C_i = (−1)^i(1, t_i, t_i², t_i³). Then every set of five corners is odd, D = (V − 3)/2, and d = h(h − 1)/2 with h = ⌊(V − 1)/2⌋; q = 0 for odd V and q = V − 3 for even V.
*Proof.* Let X = {i₀ < … < i₄}, s = Σi_k. The four vectors without i_k have determinant (−1)^{s − i_k} times a positive Vandermonde determinant, so λ at i_k is (−1)^{s + i_k + k}. The product of the five signs is (−1)^{6s + 10} = 1, so the number of negative λ is even: X is odd. All edges are present, so D = (V − 3)/2 by 3.3(i). All λ are positive exactly if odd and even numbers take turns in X, and never are all negative. Triangulate from corner 1. By Gale's rule the tetrahedra without 1 are {i, i+1, j, j+1}, 2 ≤ i, i + 2 ≤ j, j + 1 ≤ V; with 1 they take turns exactly if i and j are even. So d is the number of pairs of even numbers in [2, V − 1]. The sign of {i, i+1, j, j+1} is +, that of {1, i, i+1, V} is + for odd and − for even V; there are V − 3 of the latter. ∎ (These maps are the family of the note n4-bounds.)

**Proposition 3.6 (maps by odd edges, any signs; ONE READER, EXACT tests).** On every closed oriented triangulated 3-manifold, with E₊ = number of edges that lie in an odd number of positive tetrahedra, for d ≥ 0: 4d ≤ F − V + E₊/2 − q/2. So d ≤ F/4 + E₊/8, and for convex shapes d ≤ V²/8 + E₊/8. If all tetrahedra are positive, then exactly 3F/2 − 4d = A₁ + V/2 + Σ(δ_e − 1)/2 with the positive integers δ_e = k_e − 2w_e.
*Proof.* 4d = Σw_v − A₁, −A₁ ≤ q/2, and Σw_v = Σw_e − (p − q) (this is (I1), whose proof uses only that K is a closed manifold). So 4d ≤ Σw_e − p + 3q/2. By Lemma 1.7(f), w_e ≤ p_e/2 − 1 + [p_e odd]/2, and Σp_e = 6p. So 4d ≤ 3p − E + E₊/2 − p + 3q/2 = 2F − E − q/2 + E₊/2, and E = F + V. For q = 0 insert w_e = (k_e − δ_e)/2: 4d = 3F − ½Σδ_e − F − A₁, and ½Σδ_e = ½Σ(δ_e − 1) + (F + V)/2. ∎

**Proposition 3.7 (equator identity; ONE READER, EXACT tests).** Let y be general, h_i = ⟨y, C_i⟩. An edge is *split* if h has different signs at its ends; a tetrahedron is split if h takes both signs on it, and then k_t (3 or 4) is the number of its split edges. On every closed oriented 3-manifold 4d = 2Σ{w_e : e split} − Σ{s_t(k_t − 2) : t split}.
*Proof.* Let g be the piecewise linear map. The set g^{-1}(y^⊥) is a closed surface S cut by K into triangles and quadrilaterals, one in each split tetrahedron, with corners on the split edges. The degree of g restricted to S, as a map to y^⊥ − 0, is d: take z in y^⊥ general; its preimages lie in S and the local signs agree. The image of a face in t is a convex k_t-gon that misses 0; seen from 0 it is a convex spherical polygon with angles in (0, π) and orientation s_t, so its area is s_t(angle sum − (k_t − 2)π). The areas add up to 4πd. Around the corner on a split edge e the signed angles add up to 2πw_e (the winding number of the link polygon of e in the plane ℝ⁴/span(C_a, C_b)). Divide by π. ∎

**Three small rules (TWO READERS).** (R1) If C_v is replaced by −C_v, d becomes d − w_v. (R2) d(P) + q(P) ≤ d(Q_v) + q(Q_v) + q_v. *Proof.* (R1): by (I2) d − w_v is the sum of s_t over the t without v whose cone contains C_v; compute the changed degree with u near C_v. (R2): d(P) − d(Q_v) = Σg(v + T) is at most the number n of T with λ_v > 0, and q(Q_v) = q(P) − q_v + n. ∎

## 4. An identity at every single corner

For a tetrahedron t and a corner w not in t write C_w = Σ α_x(t,w)C_x over the corners x of t. Put

N1(w) = Σ s_t over the t without w for which exactly one α_x(t,w) is positive, N1′(w) = the same with "exactly one is negative",

P_w = Σ s_t over the t at w, and A₁, w_w as in sections 1 and 3.

**Theorem 4.1 (TWO READERS).** For every shape, every vertex map and every corner w:
- (E1) w_w = A₁ − N1(w);
- (E2) A₁ = P_w/2 − w_w + N1′(w);
- (E3) 4w_w = P_w + 2N1′(w) − 2N1(w);
- (E4) 4d = (V − 1)A₁ − Σ_w N1(w).

*Proof.* (E1) Let δ be small and general; u = −C_w + δ is general. For t without w the coordinates of u are near −α_x(t,w), so exactly one of them is negative iff exactly one α is positive: these t give N1(w). For t at w the coordinate at w is near −1, so exactly one is negative iff the three others are positive: these give w_w. So A₁ = N1(w) + w_w.
(E2) Take u = C_w + δ. The t without w give N1′(w). For t at w the coordinate at w is positive; let a_k(δ) be the sum of s_t over the t at w for which exactly k of the three others are negative. Then A₁ = N1′(w) + a₁(δ), and with −δ, A₁ = N1′(w) + a₂(δ). Also a₀(δ) = w_w and a₃(δ) = a₀(−δ) = w_w, and a₀ + a₁ + a₂ + a₃ = P_w. So a₁ = P_w/2 − w_w.
(E3) is (E2) minus (E1). (E4): sum (E1) over w and use Σw_w = 4d + A₁. ∎

The proof uses only that A₁ and w_w do not depend on u (for A₁ see Hattori and Masuda under "Credit").

**Corollary 4.2 (TWO READERS).** With D = A₁ + q/2 ≥ 0: 4d ≤ (V − 1)D + (V − 7)q/2. If q = 0, then d ≤ (V − 1)D/4, with equality for the cyclic maps of Theorem 3.5 with odd V.
*Proof.* −N1(w) is at most the number of negative t without w, so −ΣN1(w) ≤ Vq − 4q. Insert this and A₁ = D − q/2 in (E4). ∎

**The product rule.** Let χ(Q) be the orientation of five corners Q in increasing order and φ(S) = sign det(C_S) for four corners S in increasing order. Q obeys the *product rule* if χ(Q) is the product of the five φ(S), S in Q.

**Lemma 4.3.** For a tetrahedron t of K and a corner w not in t, the rule holds for Q = t + w iff the product of the signs of the four α_x(t,w) equals s_t.
*Proof.* Let w be at place k (0 to 4) of Q. By Cramer α_x = det(t with C_x replaced by C_w)/det(t). Moving C_w to its place costs |i − k| − 1 transpositions for the corner at place i, in total 6, 3, 2, 3, 6 for k = 0, …, 4, which has the parity of k. So the product of the signs of the α_x is (−1)^k times the product of φ(Q − q_i), i ≠ k. The simplex Q lies on the same side of t as P, so the orientation of t in K is (−1)^k χ(Q) against increasing order, and s_t = (−1)^k χ(Q)φ(t). Compare. ∎

**Theorem 4.4 (TWO READERS).** If q = 0 and the product rule holds for every t + w (t a tetrahedron of K, w a corner not in t), then all corners have the same number m of edges, m is even, w_w = A₁ = (m − 2)/2 at every corner, and d = (V − 1)(m − 2)/8. If moreover all edges are present, d = (V − 1)(V − 3)/8, the degree of the cyclic maps.
*Proof.* By Lemma 4.3 a positive t never has exactly one positive or exactly one negative α, so N1 = N1′ = 0. (E1): w_w = A₁. (E2) with P_w = 2m_w − 4: A₁ = m_w − 2 − w_w. So w_w = A₁ = (m_w − 2)/2 for all w, and (E4) gives d. ∎

## 5. Shapes with all edges present, near 1/6: what the holes must look like

In this section M = 0 and V ≥ 7. Then |N_v| = V − 4 and there are V − 5 inner triangles, all corners of N_v lie on its border and it has no inner edge (this is due to Perles, see "Credit"). So the *hole tree* τ_v, with a node for each tetrahedron of N_v and an edge for each inner triangle, is a tree. def(T) is as in Proposition 3.4 and def_v is its sum over N_v.

**Proposition 5.1 (ONE READER).** At every corner v: w_v = (2V − 7 − q_v − def_v)/3 and 3N1(v) − def_v − q_v = 3D − 3q/2 − 2V + 7. The right side of the second formula is the same at every corner.
*Proof.* The number of positive signs a, summed over N_v, is 4(V − 4) − (V − 5) − q_v = 3V − 11 − q_v. So def_v = Σ(a − 1 − 3c) = 2V − 7 − q_v − 3w_v. Then use (E1) and A₁ = D − q/2. ∎

**The tree bound.** Give each inner triangle of N_v a negative side in any way; let n_T be the number of inner triangles of T that are negative seen from T, and let the cost of n_T = 0, 1, 2, 3, 4 be 0, 2, 1, 0, 2. β(v) is the least total cost over all choices. It depends on K only, because the link L_v determines the hole: some corner u lies in only one hole tetrahedron (an end of the tree); by (c) these are exactly the corners with three neighbours in L_v, and the tetrahedron is u with these three. Cut it off and repeat: what is left is again a ball glued in the form of a tree, without inner corners and edges, and in such a ball a corner with r border neighbours lies in exactly r − 2 tetrahedra. B(K) = Σβ(v).

**Theorem 5.2 (ONE READER).** (i) def_v + q_v ≥ β(v) for every map. (ii) 12|d| ≤ 2V² − 7V − (5/8)B(K). (iii) β(v) ≥ (V + 1 − 3l_v)/2, l_v = number of edges of degree 3 at v; so B(K) ≥ V(V + 1)/2 − 3E3. (iv) β(v) = 0 exactly if the edges of τ_v can be divided into claws (three edges at one node) with different centres.
*Proof.* (i) In terms of z = 4 − a = number of negative triangles of T, def = 0, 2, 1, 0, 2 for z = 0, …, 4. If T has b negative border triangles, z = n_T + b. In all cases def(n + b) + b ≥ cost(n): for n = 1 the values for b = 0, 1, 2, 3 are 2, 2, 2, 5; for n = 2, b = 0, 1, 2: 1, 1, 4; for n = 0, 3 the cost is 0; for n = 4 equality. The numbers b add up to q_v.
(ii) By Proposition 3.4 with M = I = 0, 12d = 2V² − 7V − (5/2)q − 3D − Σdef_v, and Σq_v = 4q, D ≥ 0. So Σdef_v ≥ max(0, B − 4q), and (5/2)q + max(0, B − 4q) ≥ (5/8)B. For −d take the mirror image; β does not change.
(iii) Let t_j be the number of nodes of τ_v with j tree edges and m_j the number of T with n_T = j. In a tree t₁ = 2 + t₃ + 2t₄, and t₁ ≤ l_v by the claim in the proof of (T), section 1.3. Nodes with n_T ≥ 3 have at least three tree edges and those with n_T = 4 have four, so m₃ + 2m₄ ≤ t₃ + 2t₄ = t₁ − 2 ≤ l_v − 2. And V − 5 = m₁ + 2m₂ + 3m₃ + 4m₄. So twice the cost is 4m₁ + 2m₂ + 4m₄ ≥ m₁ + 2m₂ = V − 5 − 3m₃ − 4m₄ ≥ V − 5 − 3(l_v − 2) = V + 1 − 3l_v. Sum over v; Σl_v = 2E3.
(iv) Cost 0 means n_T is 0 or 3 for every T: every tree edge is given to one of its ends, and every node that gets any gets exactly three. ∎

(ii) and (iii) together are bound (2) for M = 0. So B(K) ≥ εV² for all shapes with all edges present would give a constant below 1/6 for them; that such an ε exists is not proved here. (For shapes with all edges present a constant below 1/6 is proved in another way, in [Addendum 51](../n4-all-edges-below-one-sixth/README.md).) If 12d ≥ 2V² − 12ηV², then B(K) ≤ (96/5)ηV². For cyclic shapes every hole tree is a path, and B = V(V − 5)/2 for odd V, V(V − 2)/2 for even V (choose the sides along the path; the lower bound is the count in (iii) with m₃ = m₄ = 0 and parity). Computed exactly: B lies between 19 and 40 for the 431 shapes with V = 10, and is 24, 27, 30 or 33 for 11, 270, 2,259 and 11,395 of the 13,935 shapes with V = 11.

**Proposition 5.3 (which triangles are inner; ONE READER).** A triangle F that is not in K is an inner triangle of at most two holes, and of exactly two iff F is the link triangle of an edge of degree 3. So V(V − 5) = 2E3 + number of triangles that are inner in exactly one hole.
*Proof.* Project along the plane of F = xyz. The other corners become vectors in a plane, no two opposite or parallel. F is a triangle of the hull of a set of corners containing x, y, z exactly if the vectors of the others in that set lie in an open half-plane. As F is not in K, all of them together do not, so three of them, e₁, e₂, e₃, have 0 inside their triangle (positively spanning). F is inner in N_v exactly if F is a triangle of Q_v (then both tetrahedra of Q_v at F are not in K), that is, if v lies in every positively spanning triple; call v critical. So critical corners are among e₁, e₂, e₃. There is a fourth corner w (V ≥ 7); −w lies in the cone of two of them, say of e₁, e₂; then {w, e₁, e₂} is positively spanning and e₃ is not critical. So at most two are.
Let v and u both be critical and {v, u, w₀} positively spanning. For any further corner w, −w lies in the cone of two of v, u, w₀; it must be v and u, since otherwise a positively spanning triple would miss u or v. So for every w the triangle vuw meets the plane of xyz: λ_v v + λ_u u + λ_w w = μ_x x + μ_y y + μ_z z with λ_v, λ_u, λ_w > 0 and both sides with sum 1. The μ are positive too. None is 0 by general position. If exactly one is negative, say μ_x, bring it to the left: then a point inside the edge yz is a convex combination of v, u, w, x with positive weights, which is impossible because yz is an edge of P. If two are negative, the third corner is such a combination of other corners, which is impossible too. Let f be an affine function that is 0 on v, u, x, y. Then λ_w f(w) = μ_z f(z), so f has the same sign at all other corners, and vuxy is a tetrahedron of K. The same holds for vuyz and vuzx. They close around vu, so vu has degree 3 with link triangle xyz.
Conversely let vu have degree 3 with link xyz. The three triangles uxy, uyz, uzx are border triangles of N_v, and by (c) with k = 3 the fan of (v,u) is one triangle with these three border sides; so uxyz is in N_v, and as it is not the whole hole, xyz is inner in N_v. By symmetry it is inner in N_u.
Finally, an inner triangle of a hole N_v is never in K: neither of its two facets in Q_v is in K, so both tetrahedra of K at it would contain v and be the same one. All holes together have V(V − 5) inner triangles. Different edges of degree 3 have different link triangles, because xyz is inner in the holes of both ends and in no third hole. So exactly E3 triangles are counted twice. ∎

## 6. Edges of degree 5: a sign contradiction

Two sign patterns of a pair (v,T), T in N_v, matter here: *pattern (5)*, all five signs λ of v + T positive, and *pattern (1)*, exactly one positive, at a corner of T. The *level* of a set X of five corners is defined as follows. For each corner x of X count the corners of the shape that lie on the side of x of the hyperplane through the other four, x itself included. The level is the smallest of these five numbers. Level 1 means that X = v + T for a pair (v,T) as above. The product rule (section 4) says that the number of positive λ is odd. For shapes with all edges present and 12d = 2V² − 12ηV² it is proved in [Addendum 51](../n4-all-edges-below-one-sixth/README.md), section 6, step 1, that all but O(ηV²) of the pairs (v,T) have one of the two patterns, and that for each fixed L the product rule holds for all but C_L·ηV² of the sets X of level L. Nothing is said there about sets whose level grows with V. These facts are not needed for Theorem 6.1; they are used in the remark at the end of this section.

**Theorem 6.1 (ONE READER, who derived it again line by line; also decided by two sign programs).** Let vu be an edge of degree 5 in a shape with all edges present. The link corners can be named 1, …, 5 in circular order so that the two fans are D_v(u) = {123, 134, 145}, D_u(v) = {234, 245, 125}, and W = {1234, 1245}. The following cannot all hold: the five tetrahedra at vu are positive; the six hole pairs of the two fans have pattern (5) or (1); the product rule holds for v1234, for v1245, and for 12345.

*Proof.* The naming: by Proposition 2.5 the two fans are triangulations of the pentagon without common diagonal, so they are fans from two neighbouring corners, and W is the ball between them. For five corners in an order S = (s₀, …, s₄), λ_{s_i} = (−1)^i χ(S)[S − s_i], [abcd] = sign det(C_a, C_b, C_c, C_d); the product rule says that an odd number of the λ is positive. By a reflection we may take χ(v,u,1,2,3) = +1. Put [xy] = [v u x y], A(xyz) = [v x y z], B(xyz) = [u x y z], Q(wxyz) = [w x y z], letters in increasing order.

(a) *Around the edge.* vu(i, i+1) is a tetrahedron of K, so χ(v,u,i,i+1,e) is the same for the three other link corners e. Going round, χ(v,u,x,y,z) = +1 for all x < y < z. As the five tetrahedra are positive, [i, i+1] = + (also [51] = +).

(b) *Fans.* In the order (v,u,x,y,z), x < y < z: λ_x = [yz], λ_y = [zx], λ_z = [xy], λ_v = B(xyz), λ_u = −A(xyz). Call [xy], [yz], [zx] the sides of the triangle xyz. A border side is positive by (a); a diagonal is negative in exactly one of the two triangles beside it. Pattern (5) has no negative side; pattern (1) has two if the positive λ is at a link corner and three if it is at the far end. The fan from 1 has two diagonals 13, 14, so two negative sides in all: one triangle has both. It is 134, since 123 and 145 have one diagonal each. So [13] = −, [14] = +; 123 and 145 have pattern (5), 134 has pattern (1) with λ₁ > 0. In the same way at u: [24] = −, [25] = +; 234 and 125 have pattern (5), 245 has pattern (1) at 2. So A = −, B = + on 123, 145, 234, 125, and A = +, B = − on 134, 245 (the values that are read off at both ends).

(c) *The two tetrahedra of W seen from v.* 1234 and 1245 are facets of the hull of the corners other than v, u and are visible from v. So v and 5 lie on opposite sides of 1234, v and 3 on opposite sides of 1245: χ(v1234) = χ(v1245) = −κ, κ = χ(12345). Put a = A(124). The product rule for v1234 (faces 1234, v234, v134, v124, v123) gives −κ = Q1234·(−)(+)·a·(−) = Q1234·a; for v1245 (faces 1245, v245, v145, v125, v124) −κ = Q1245·(+)(−)(−)·a = Q1245·a. So Q1234 = Q1245 = −κa =: r.

(d) *Three plane pictures.* For vectors X, Y, a, b, c, d of ℝ⁴ put [ab]′ = det(X,Y,a,b). Then [ab]′[cd]′ − [ac]′[bd]′ + [ad]′[bc]′ = 0, so the three terms never all have one sign.
- With X, Y = C₁, C₄ and v, 2, 3, 5: the terms have the signs a·Q1345, −r, −r. So Q1345 = a·r.
- With C₂, C₅ and u, 1, 3, 4, b = B(235): signs Q2345, −b·r, −Q1235. With C₂, C₃ and u, 1, 4, 5: signs Q2345, −Q1235, +b·r. If Q2345 = −Q1235, one of −b·r, +b·r has that same sign and one of the two rules fails. So Q2345 = Q1235.

(e) *The link five.* The product of its five signs is Q2345·Q1345·Q1235·Q1245·Q1234 = (a·r)·r² = a·r = −κ. The product rule asks for κ. Contradiction. ∎

**Lemma 6.2 (which other corners are where; ONE READER).** In the setting of Theorem 6.1 let z be a corner outside v, u, 1, …, 5. The six points 1, …, 5, z split three against three (all edges are present), and the two link corners on the side of z form one of the pairs 12, 14, 24. Let n₁₂, n₁₄, n₂₄ be the numbers of such z. For V ≥ 9 the level of 12345 (with v, u beyond) is 3 + min(n₁₂, n₁₄, n₂₄).
*Proof.* Every z is a corner of the hull of the corners other than v, u, and 1234, 1245 are facets of it. So z is on 5's side of 1234 and on 3's side of 1245. Two of six points lie on the same side of the plane of the other four exactly if they are on different sides of the split. So 3 and 5 are not on the side of z. For i in {1, 2, 4} the corners on i's side of the plane of the other four link corners are i, v, u and the z whose pair is 124 without i; for i = 3, 5 the corners v, u are on the other side. ∎ (In 1,355 edges of degree 5 of real shapes with 7 to 23 corners one of the three numbers is 0 in all but 58. EXACT.)

*Use.* With the rule near 1/6 ([Addendum 50](../n4-one-sixth-all-shapes/README.md), Theorem 7) this gives: if all edges are present and 12d ≥ 2V² − 12ηV², at most 1237ηV² edges have degree 5 and level 3, up to terms of lower order (ONE READER). The edges with a higher level are not bounded.

## 7. Removing corners is the same problem as counting edges of degree 4

All edges are present in this section, V ≥ 8. β(P) = number of edges of degree not 4. For a corner x put c(x) = β(P) − β(P − x), P − x the hull of the other corners, and b(x) = number of edges at x of degree not 4. Two statements about all such shapes:

**(NB)** β(P) = o(V²). **(CR)** For every ε > 0 every such P with V ≥ V₀(ε) has a corner x with c(x) ≤ εV.

Neither is proved. (NB) would give the constant 1/8 for all shapes with all edges present (by the grid theorem of the addendum on 1/6).

**Lemma 7.1.** Let s(ab) be the number of tetrahedra of N_x at the edge ab of N_x and s(u) the number at the corner u. Then the edge xu has degree s(u) + 2, and deg_P(ab) = deg_{P−x}(ab) + 2 − s(ab); degrees of edges not in N_x do not change.
*Proof.* The tetrahedra of N_x at u form a polygon divided into s(u) triangles without inner corner, so it has s(u) + 2 border sides. Every edge ab of N_x lies on its border, a 2-sphere, so in two border triangles; P has at ab the tetrahedra of P − x except the s(ab) in N_x, and the two over these border triangles. ∎

**Theorem 7.2 (TWO READERS).** Σ_x c(x) ≤ 2β + 3·E3 + 5·E5 ≤ 7β. So (CR) and (NB) are equivalent.
*Proof.* c(x) = b(x) + Σ over the edges ab not at x of ([deg_P ≠ 4] − [deg_{P−x} ≠ 4]). A term is +1 only if deg_P(ab) = k ≠ 4 and deg_{P−x}(ab) = 4. Then x is one of the k corners on the ring of ab, and the degree in P − x is k − 1 + r with r ≥ 0 (one or more hole tetrahedra replace the two at x). So k is 3 or 5, and ab counts for at most k corners x. Sum over x; Σb(x) = 2β.
(NB) ⇒ (CR): some corner costs at most 7β/V. (CR) ⇒ (NB): the shape P − x again has all edges present; remove cheap corners one after the other. ∎

**Theorem 7.3 (TWO READERS; one finite step by computer).** c(x) ≤ 12·b(x) at every corner x. So (NB) is also equivalent to: for every ε > 0 every large shape has a corner with at most εV edges not of degree 4.
*Proof.* Call u ≠ x *normal* if xu has degree 4 (u lies in exactly 2 tetrahedra of N_x), otherwise *exceptional*; there are b = b(x) exceptional corners. Count the edges ab of N_x that give +1; they have s(ab) ≠ 2.
(i) *Both ends exceptional.* All edges of N_x lie on a triangulated sphere, so they form a planar graph: at most 3b.
(ii) *One end u normal, the other, v, exceptional.* Then s(uv) = 1, and u is a tip of the fan at (x,v) that lies in only one of its triangles. A fan with one triangle has 3 tips, any other has 2 + (number of its triangles with three inner sides). A triangle with three inner sides at v comes from a T in N_x with 3 inner triangles (one such v) or 4 (four such v). So there are at most 2b + n₁ + n₃ + 4n₄ of these edges, n_j = number of T with j inner triangles (n₁ is also the number of corners in only one hole tetrahedron). The hole is a tree, so n₁ = n₃ + 2n₄ + 2 ≥ (n₃ + 4n₄)/2, and n₁ ≤ b. Together at most 5b.
(iii) *Both ends normal.* s(uv) = 1. Let {p,q,u,v} be the hole tetrahedron at uv. The second hole tetrahedron at u is {p,q,u,a}, the second at v is {p,q,v,a′}, and a ≠ a′ because pq is not an inner edge. The edge changes to degree 4, so its degree in P is 5. *Finite step:* (1) the ring of uv is {x,p,q,a,a′}; (2) one pair pq carries at most one such edge uv. The corners p and q lie in at least 3 hole tetrahedra, so both are exceptional, and by (i) there are at most 3b pairs pq, so at most 3b such edges.
Sum: c(x) ≤ b + 3b + 5b + 3b = 12b.
*The finite step.* Named corners: for (1) x, p, q, a, u, v, a′ and one or two further ring corners (8 or 9 corners, 6 cases); for (2) x, p, q and two groups of four consecutive fan corners that share 3, 2, 1 or 0 corners (8 to 11 corners, 16 cases). Unknowns: the orientations of all sets of five named corners. Conditions: every six corners split three against three; the three-term relations on every seven; the named tetrahedra of K (the five at uv, and for (1) also xuap, xuaq, xva′p, xva′q) have all other named corners on one side; the named hole tetrahedra have exactly x alone on one side. All 22 cases have no solution. This was decided by a sign solver with three separately written encodings; the refutations were checked with drat-trim, and by one reader with a checker of his own. ∎

The largest c(x)/b(x) seen is 2.43. So corner removal gives no shortcut: it trades the goal for the goal. It says nothing against (NB).

**Proposition 7.4 (ONE READER).** Taking out a corner x leaves the degree of an edge vw alone or changes it to at most k(vw) + min(k(xv), k(xw)) − 4. So for a set S of m corners the sum of the single costs in degree, Σ(d(P) − d(P − x)), and d(P) − d(P − S) differ by at most (2^m − m − 1)·L, L = largest degree of an edge with both ends in S.
*Proof.* By Lemma 7.1 the changed degree is k(vw) − 2 + s(vw), and s(vw) is at most the number of hole tetrahedra at v, which is k(xv) − 2. For the second part remove the corners x₁, …, x_m in turn. The cost of x_i changes by at most the overlap bound of Theorem 10.2 for each earlier corner; by the first part degrees inside S at most double in each step, so the change is at most L·Σ_{j<i} 2^{j−1} = (2^{i−1} − 1)L. Sum over i. ∎

## 8. Shapes with all edges present and 7.5·V edges not of degree 4

**Theorem 8.1 (ONE READER; hand proof with a finite check in exact fractions by two programs).** For all large even V there is a shape with all edges present and β = 7.5V. The list of its tetrahedra is given by one rule. (EXACT: the same list is realised for every even V from 18 to 82.)

So β = o(V²) cannot be sharpened to a bound below 7.5V, and the bounds of about 8V known for special classes (section 9) have the right order. This is no counterexample to (NB).

*Construction.* V = 2k, labels in ℤ/2k; label 2j is p_j, label 2j + 1 is q_j. h = 2π/k, f(t) = (1, cos ht, sin ht, cos 2ht, sin 2ht), p_j = f(j). q_j is p_j with its complex coordinate r (r = 1, 2) multiplied by exp(−a x² + c x⁴ + i(s x − b x³)), x = rh, (s,a,b,c) = (0.2494, 0.0756, −0.0135, −0.0319). *List L_k:* take all {i, i+1, j, j+1} with four different labels mod 2k. Remove the orbits under shift by 2 of {−1,0,1,2}, {0,1,2,3}, {−3,−2,1,2}, {−2,−1,2,3}, {−1,0,2,3}, {9,10,1,2}, {11,12,2,3}. Add those of {1,2,3,6}, {−2,1,2,3}, {−3,−1,1,2}, {0,1,3,5}, {1,2,−8,−6}, {9,0,1,2}, {10,0,1,2}.

*Proof.* We show that for all large k the points are the corners of a simplicial polytope with facet list L_k.

*Step 1, exact formula.* Let D = d/dt. On the span of the coordinates of f, q_j = (exp(sD + aD² + bD³ + cD⁴)f)(j), because D acts on e^{irht} as i·rh. There D⁵ = −5h²D³ − 4h⁴D, so the operator equals G_h(D) = Σ_{m≤4} G_m(h)D^m, with G_m(h) → G_m, the Taylor coefficients of exp(sz + az² + bz³ + cz⁴). For p put G = 1. With S(x) = (2/h) sin(hx/2), det(f(t₁), …, f(t₅)) = C·h^{10}·Π_{i<j} S(t_j − t_i), C > 0 a constant. As det is linear in each point, for five labels with integer times t_i

det(v₁, …, v₅) = C·h^{10}·[Π_i G^{(i)}_h(D_i)] Π_{i<j} S(t_j − t_i). (∗)

*Step 2, limit.* Let k run through a sequence and take five labels for each k. After passing to a subsequence every cyclic distance of two labels is constant or tends to infinity. "Bounded distance" divides the labels into clusters with fixed relative positions. Cut the circle in a gap that tends to infinity and lift to integers. For a pair from two clusters S > 0, and S^{(m)}/S → 0 for m ≥ 1, since |S′/S| = (h/2)|cot(hx/2)| ≤ 1/dist(x, kℤ) and S″ = −(h²/4)S. In one cluster S(x) → x with all derivatives. By the Leibniz rule in (∗)

det = C·h^{10}·Π(S over pairs of different clusters)·(Π_clusters Δ(cluster) + o(1)), Δ(l₁, …, l_r) = [Π G^{(i)}(D_i)] Π_{i<j}(t_j − t_i).

For a label q the powers of t in the Vandermonde determinant become, with y = t + s and c′ = c + a²/2 = −0.02904232: 1, y, y² + 2a, y³ + 6ay + 6b, y⁴ + 12ay² + 24by + 24c′.

*Step 3, signs needed.* Δ of one label is 1. For T in L_k in cyclic order and another label l we need a sign e(T) that does not depend on l with e(T)·det(T,l) > 0. (a) T in one cluster: e = sign Δ(T) ≠ 0; for l far this is enough, for l near we need e·Δ(T,l) > 0 for every other integer l. (b) T = {i,i+1} ∪ {j,j+1} with both gaps tending to infinity: e = +1; needed are Δ(A,A+1) > 0 and Δ(A,A+1,l) > 0 for A = 0, 1 and all integers l ≠ A, A+1. (Moving l past a pair is an even permutation.)

*Step 4, the finite check.* In exact fractions, Δ computed by differentiating Vandermonde products: the seven added tetrahedra have the right sign for all integers l (values up to a root bound, then the leading sign); {A, A+1, A+d, A+d+1} with A = 0, 1 and d = 2, …, 13 has the right sign for all l exactly when it is not in the list of removed ones (24 cases, 7 failures, and these are the 7 removed); for d ≥ 14 all Δ are positive (polynomials in two variables with coefficients ≥ 0 after a substitution, and finitely many strips in one variable); and the facts in (b) hold.

*Step 5.* If infinitely many k had T in L_k and l with a wrong or zero sign, a subsequence as in Step 2 would contradict Step 4. So for k ≥ k₀ every member of L_k is a facet.

*Step 6, nothing else.* The full cyclic list has each triangle an even number of times. The removed and the added orbits have the same boundary mod 2 (a condition on labels of span ≤ 14, so checking V = 60 settles all larger V). So each triangle of L_k lies in exactly two members. The facets of a polytope are connected through triangles, so L_k is all of them.

*Step 7, degrees.* Edges {i,j} at cyclic distance > 14 lie in exactly the four tetrahedra {i−1,i or i,i+1} ∪ {j−1,j or j,j+1}. Edges {i,i+1} have degree V − 4 or V − 5. The degrees of the others do not depend on k. V = 60 gives per corner: degree 3: 3; degree 5: 3; degree 7: ½; degree V − 5: ½; degree V − 4: ½; all others 4. So β = 7.5V, and all pairs occur. ∎ (k₀ is not explicit. The fixed numbers of the construction work at V = 400, 600, 1000 and fail at 200, 250, 300; for V ≤ 82 other numbers were used.)

## 9. Sewn shapes: few edges not of degree 4

Let K be a 3-sphere with n corners and all edges present. An edge pq is *universal* if its degree is n − 2, that is, if its link passes through all other corners. *Sewing step* (Shemer): choose a universal edge pq and a tetrahedron pquv at it; let Π be the link of pq without the edge uv; remove the tetrahedra pq∗Π and put in the cone from a further corner x over the boundary of pq∗Π. For shapes, x is placed beyond the facets at pq other than pquv. A shape is *totally sewn* if it comes from the 4-simplex by such steps with any choices. Cyclic shapes are totally sewn.

**Theorem 9.1 (ONE READER).** Every totally sewn shape with V ≥ 6 corners has β ≤ 8V − 35.

*Proof.* *One step n → n + 1, n ≥ 7.* Write Π = (u = y₁, y₂, …, y_{n−2} = v); u, y₂, y_{n−3}, v are different. The boundary of pq∗Π consists of pww′, qww′ (ww′ an edge of Π), pqu, pqv. Counting tetrahedra: xp and xq have degree n − 1, xu and xv degree 3, xw degree 4 for the inner corners w of Π. The degree of pq drops from n − 2 to 3; pu, pv, qu, qv and every edge of Π gain 1; all others keep their degree.

*Universal edges.* An edge of the changed sphere K′ is universal iff its degree is n − 1. An old edge that was not universal had degree ≤ n − 3 and has now at most n − 2. So the universal edges of K′ are xp, xq and those old universal ones that gained 1; these lie among pu, pv, qu, qv and the edges of Π.

*The set 𝒞.* Let 𝒮(K) be the union of the edge sets of the links of all universal edges, and 𝒞(K) = {edges of degree not 4} ∪ 𝒮(K). *Claim: 𝒞(K′) has at most 8 edges that are not in 𝒞(K).* The links of the two added universal edges are Π + uq + qv (for xp) and Π + up + pv (for xq). For the surviving ones: for e in Π the edge pq of its link is replaced by px, xq; in the link of pu the edge qy₂ is replaced by qx, xy₂; in the link of qu the edge py₂ by px, xy₂; the same at v with y_{n−3}. Π is part of the link of pq, so it lies in 𝒮(K). So 𝒮(K′) minus 𝒮(K) lies in {up, uq, vp, vq, xp, xq, xy₂, xy_{n−3}}, and xy₂ occurs only if up or uq is universal in K, xy_{n−3} only if vp or vq is. Old edges whose degree changes are pq (in 𝒞(K)), the edges of Π (in 𝒮(K)), up, uq, vp, vq. Added edges of degree not 4 are xp, xq, xu, xv. So 𝒞(K′) minus 𝒞(K) lies in {xp, xq, xu, xv} ∪ {up, uq, xy₂} ∪ {vp, vq, xy_{n−3}}. If xy₂ occurs, up or uq is universal in K; its degree is n − 2 ≥ 5, so it is in 𝒞(K) already. So each of the last two groups gives at most 2, together 4 + 2 + 2 = 8.

*End.* A shape with 7 corners has 21 edges, so β ≤ 21 + 8(V − 7) = 8V − 35 for V ≥ 7. For V = 6 the only shape with all edges present has β = 6. ∎

No convexity is used. **Consequence (ONE READER).** With the grid theorem of the addendum on 1/6, |d| ≤ F/4 + 6F/m + 9m²V + 126m²β for every m, taken with m about V^{1/3}: every vertex map on a totally sewn shape has |d| ≤ V²/8 + O(V^{5/3}), and 1/8 is best possible in this class (cyclic shapes).

**Theorem 9.2 (ONE READER).** Shapes with at most m orbits of corners under affine symmetries, m fixed, have |d| ≤ V²/8 + o(V²) for every vertex map. *Idea.* Move the shape so that the symmetry group is a finite subgroup of O(4); up to bounded index it lies in a torus SO(2) × SO(2). In the limit the group is a circle or the whole torus. In the torus case at most V²/4 + o(V²) edges are left, and Theorem M gives 3/32. In the circle case all tetrahedra at almost every edge xy have the form {x,x′,y,y′}, every pair of neighbours occurs, so the link of xy is a cycle that is a complete bipartite graph, so a 4-cycle; so β = o(V²), and the grid theorem applies. *Full proof: file [proofs/P651.md](proofs/P651.md).*

## 10. Two corners at once, and long edges

d is taken with its sign, d ≥ 0. For a set S of corners cost(S) = d(P) − d(P − S). The *overlap* of two corners is I(v,w) = cost(v) + cost(w) − cost(vw).

**Lemma 10.1 (formula; TWO READERS).** Let D_v be the set of triangles t with w + t in N_v, D_w the set of triangles t with v + t in N_w, and W the set of tetrahedra of the surface of P − v − w that have both v and w on their outer side. Then I(v,w) is the degree of the closed surface Z made of the tetrahedra of P at the edge vw, minus v∗D_w, minus w∗D_v, plus W.
*Proof.* Take the surfaces of P, P − v, P − w, P − v − w with signs +, −, −, +. A tetrahedron of P − v is in P or not according to whether v lies on its inner or outer side, and so on. A tetrahedron cancels unless it is of one of the four kinds named. A sum of closed surfaces is closed. ∎

**Theorem 10.2 (TWO READERS).** Let all edges be present and let k be the degree of vw. Then |I(v,w)| ≤ k − 3 for k ≥ 4, and ≤ 1 for k = 3.
*Proof.* *Step A, for every shape:* |I| ≤ c + |W|, c = number of triangles in both D_v and D_w. Let H be the plane through C_v and C_w, S its unit circle. Count Z at a general point q of S outside the short arc from C_v to C_w. The tetrahedra at vw miss q. A tetrahedron v + t or w + t meets S only if 0 lies in the image of t after dividing by H, and then in an arc from C_v or C_w to a point p_t. A tetrahedron of W meets S in nothing or in an arc from one p_t to another. Every arc is shorter than half a turn. Z is closed, so at each p_t the ends pair off with opposite signs. The arcs form closed loops and paths between C_v and C_w; close the paths from one to the other by the short arc. With σ arcs from W the number of turns is at most 1 + ⌊σ/2⌋ (from v to w), ⌊(σ+1)/2⌋ (from v to v or w to w, σ ≥ 1), ⌈σ/2⌉ − 1 (loops). For σ ≥ 1 each is at most σ. A path with σ = 0 has at most one turn and uses up a common triangle. Every tetrahedron of W is used at most once.
*Step B.* With all edges present |W| = k − 3 (Proposition 2.5). For k ≥ 4, c = 0, because the two discs have no common diagonal (Lemma 2.4) and a common triangle would have one. For k = 3, W is empty and c = 1. ∎ (With missing pairs the bound is false: V = 8, 23 edges, k = 3, overlap 2. EXACT.)

**Proposition 10.3 (near 1/6 two ordinary corners are not cheap together; TWO READERS).** Let all edges be present and 12d = 2V² − 12ηV². There is s = O((η + 1/V)^{1/2}) such that all but sV corners cost at least (2/3 − s)V, and for two such corners cost(vw) ≥ (4/3 − 2s)V − max(k − 3, 1). So such a pair costs 2V/3 or less only if its edge lies in at least (2/3 − 2s)V tetrahedra.
*Proof.* By (I4) cost(v) = Σg(v + T). Compare with w_v = Σc(T): cost(v) = w_v − x_v + y_v, where x_v counts the T with a = 4 and λ_v < 0, and y_v those with a = 0 and λ_v > 0 (a = number of positive λ at corners of T). A T with a = 0 has def = 2, so by Proposition 5.1 3w_v ≤ 2V − 7 − 2y_v and cost(v) ≤ (2V − 7 + y_v)/3. The pairs counted in x_v and y_v have neither pattern (5) nor pattern (1), so Σ(x_v + y_v) ≤ 36ηV² (rule near 1/6, addendum on 1/6). Also Σw_v = 4d + A₁ ≥ 4d − q/2 and q ≤ (24/5)ηV². So the numbers (2V − 7 + y_v)/3 − cost(v), which are ≥ 0, add up to O(ηV² + V), and all but sV of them are at most sV. Now use Theorem 10.2. ∎

**Long edges.** Must a shape with many tetrahedra have an edge in a fixed share of V tetrahedra? This is open. For one class it is true. A *grown* shape starts from a 4-simplex; each further corner is placed infinitely close to an old corner (closer than all earlier choices require), in general position. Cyclic shapes and sewn shapes can be grown in this way.

**Theorem 10.4 (TWO READERS).** Every grown shape with F ≥ cV² has an edge in at least c²V/60 tetrahedra.
*Proof.* *Window lemma.* Divide the corners into clusters. Let near be the number of pairs inside a cluster, F_far the number of tetrahedra with corners in four different clusters, D the largest degree of an edge. Every other tetrahedron has an edge inside a cluster, so D ≥ (F − F_far)/near.
*Tree.* When x is placed at p, replace the leaf p by a node with the two children p and x. The final corners are the leaves. A corner of an earlier shape is a node, and the *image* of a final corner at that time is the node above it.
*Fact.* A final tetrahedron whose four images at some time are different is a tetrahedron at that time (take the limit of its supporting hyperplane), and each tetrahedron at that time has exactly one such descendant, because its triangles have one tetrahedron on each side.
*Clusters.* Let N = 20/c; for V < N the claim is trivial. A node is *big* if it has at least N leaves. A big node with two big children is a branch node; there are at most V/N of them. The other big nodes form at most 2V/N chains. Walk down each chain and collect the leaves that hang at small children; start another segment as soon as N leaves are collected: at most 3V/N segments. A cluster is the set of leaves of one segment, or all small leaves of one branch node. Clusters have at most 3N leaves, so near ≤ 3NV/2.
*Far tetrahedra.* Look at the last split v that separates two of its images. (a) v lies in a segment with bottom point y. Two corners in small children of the segment would be in one cluster. So one corner hangs at a small child, one lies below y, and the two others were separate before. When y appears the four images are different, so this is a tetrahedron at the corner y at that time: fewer than 2V for each segment, together 6V²/N. (b) v is a branch node. At least one corner lies below a big child Y of v. When Y appears this is a tetrahedron at Y: fewer than 2V for each big child, at most 2V/N big children, together 4V²/N. So F_far ≤ 10V²/N = cV²/2, and D ≥ (cV²/2)/(3NV/2) = c²V/60. ∎ (When all edges are present the statement is trivial, because the last placed corner has an edge of degree V − 2. It matters for shapes with missing pairs.)

## 11. Missing pairs, edges of degree 3 and odd edges alone cannot go below 1/6

**Theorem 11.1 (ONE READER; the repaired count of the edges of degree 5 by one further reader).** Let n₀ ≥ 5, t ≥ 1, V = 5^t·n₀. There is a triangulated 3-sphere with V corners in which
1. exactly (V − n₀)/2 pairs of corners are not joined,
2. E3 ≥ (V²/6)(1 − 25^{−t}) − 2V,
3. Odd ≥ (V²/3)(1 − 25^{−t}) − 5V.

V²·25^{−t} = n₀², so for fixed n₀ these are at least V²/6 − O(V) and V²/3 − O(V), what Corollary 1.10 asks of E3 and Odd at 1/6. So no argument that uses only "3-sphere, almost all edges" can show E3 ≤ (1/6 − ε)V² or Odd ≤ (1/3 − ε)V². The count of edges of degree 6 is different: all but O(n) of the 4n² pairs of an added corner and an old corner have degree 6, so these spheres have about V²/6 edges of degree 6, while a convex shape near 1/6 has almost none (Corollary 2.2). We do not claim that these spheres are surfaces of convex shapes, and we claim no map of large degree on them.

*Proof: one step from n to 5n corners.* **Input.** A sphere S′ with n ≥ 5 corners, a corner x′ joined to all others, and a closed path G of edges in the link of x′ that visits each other corner once. Start: S′ = surface of the cyclic shape C(n₀,4), x′ = 0, G = 1, 2, …, n₀ − 1.

**(a) Stripes** (after Nevo, Santos and Wilson, section 4.3). Let m = 4n, corners 0, …, m − 1 mod m. The tetrahedra of C(m,4) are the sets {i,i+1,j,j+1} with four different members; call this one the *square* (i,j) and i + j mod m its *sum*. For k mod n let B_k be the set of the squares with sum 4k − 2, 4k − 1, 4k or 4k + 1.
*Claim 1. B_k is a shellable 3-ball with all m corners on its border.* Adding 2 to every corner number adds 4 to every sum, so take k = 0. The squares with i in [1, 2n−1], j in [2n+1, 4n−1] and sum in {4n−2, …, 4n+1} lie in the join of the paths 1..2n and 2n+1..4n. In every row and column they form an interval, and they are connected, so they form a shellable ball B′ (Nevo, Santos, Wilson, Lemma 4.1(3)). The join is a triangulation of the hull of two skew segments with all corners on the surface, so all corners of B′ are on its border. The squares of B₀ not in B′ are t′ = {−2,−1,0,1} and t″ = {2n−2, 2n−1, 2n, 2n+1}. The faces {−2,−1,1}, {−1,0,1} of t′ lie in the squares {−2,−1,1,2}, {−1,0,1,2} of B′; its other two faces lie in {−3,−2,−1,0}, {−3,−2,0,1}, which are not in B₀; the edge {−2,0} is not in B′. So t′ meets B′ in two triangles with a common edge, and adding it gives a ball. The same holds for t″, which is disjoint from t′.
*Claim 2. The inner edges of B_k are the pairs ab, not neighbours on the m-circle, with a + b = 4k or 4k + 1.* Such a pair lies in the squares (a,b), (a−1,b), (a,b−1), (a−1,b−1) with sums s, s−1, s−1, s−2, s = a + b (one drops out at distance 2). All are in B_k exactly if s is 4k or 4k + 1. A neighbour pair lies in squares of several stripes.

**(b) Cones and exchanges.** Replace every B_k by the cone from an added corner w_k over its border. This is a sphere; w_k is joined to all m old corners, and exactly the edges of Claim 2 are gone. Let (i,j) have sum 4k − 2 and put g = {i,j}, f = {i+1,j+1}; for sum 4k + 1 put f = {i,j}, g = {i+1,j+1}. In both cases the two triangles that contain g are border triangles of B_k, f is an edge of Claim 2, and the two cone tetrahedra at them have the common triangle g + w_k. Exchange them for the three tetrahedra f + g, f + g₀ + w_k, f + g₁ + w_k. Different squares use different tetrahedra and make different edges, so all exchanges can be done, and every pair of Claim 2 is reached once. *We leave out the 2n − 1 squares that contain both corners 1 and 2.* So the missing pairs of old corners are {1,3}, {2,4i+2} and {1,4i}, i = 1, …, n − 1.

**(c) A polygon of the added corners.** After the cones the link of the edge 12 is the closed path x₁w₁x₂w₂…x_nw_n with x₁ = 0 and x_k = 4k − 3 for k ≥ 2; the exchanges did not touch it. For every k exchange the two tetrahedra at the triangle 1 2 x_k for the three at the added edge w_{k−1}w_k. Now the link of 12 is the closed path w₁…w_n. Remove the n tetrahedra at 12. The rest is a ball B with border {1,2}∗(w₁…w_n), and the simplices of B with all corners among 1, 2, w₁, …, w_n are exactly those of the border.

**(d) Putting in the smaller sphere.** G cuts the link of x′ into two discs without inner corners. Let H be one of them, yy′ an edge of G, T = x′∗H, a ball with n − 3 tetrahedra and with all corners and edges on its border H + x′∗G. The closed path G⁺ (G with x′ put between y and y′) visits all n corners and cuts the border of T into the discs H₁ = H + x′yy′ and H₂ = x′∗(G without yy′). S′ without T is a ball; add the cones 1∗H₁ and 2∗H₂ over them. The result B′ is a ball with border {1,2}∗G⁺. Name the corners of G⁺ in cyclic order w₁, …, w_n and let S be B and B′ glued along the border. By (c) a simplex that is in both lies in the border, so S is a simplicial complex, a 3-sphere with 5n corners.

**(e) S is an input for the next step, with x = 7.** Corner 7 is joined to all others, because all missing pairs of old corners contain 1 or 2. The closed path in its link: go through 8, 9, …, 4n−1, 0, 1, …, 6 and back to 8, and between j and j + 1 insert w_k, 4k = 7 + j, whenever j ≡ 1 mod 4. The following are triangles of S: {7,j,j+1} for j ≡ 2, j ≠ 6 (in the square (7,j) of sum ≡ 1, which came back in (b)); for j ≡ 3, j ≠ 7 (the squares (6,j), (7,j) have sums ≡ 1 and 2, a border triangle of stripes); for j ≡ 0 (in the square (6,j), for j = 4 in (4,6), of sum ≡ 2, which came back); {7,j,w_k} and {7,j+1,w_k} for j ≡ 1 (7 + j = 4k and 7 + j + 1 = 4k + 1, so both pairs are exchange edges f of stripe k); the exception {6,7,w₃} for j = 5 ({4,6,7} lies in {4,5,6,7}, sum 10, and {3,4,6,7}, sum 9, so {6,7} is on the border of B₃); {6,7,8} (in {5,6,7,8}, sum 12, and {6,7,8,9}, sum 14).

**Counts.** *Missing pairs:* those of S′ and 2n more ({1,2}, {1,3}, {1,4i}, {2,4i+2}); over t steps (V − n₀)/2. *Degree 3:* there are 2n² − n pairs with a + b ≡ 0 and 2n² − 2n pairs, not neighbours, with a + b ≡ 1 mod 4; without the 2n − 1 omitted ones 4n² − 5n + 1 exchange edges came back, each in exactly three tetrahedra. *Degree 5:* let ab have distance ≥ 3. If a + b = 4k − 2, only the square (a,b) is in stripe k, where ab is the edge g and one tetrahedron f + g is left at ab. The other three are in stripe k − 1; the cone and the exchanges at (a−1,b) and (a,b−1) turn their part of the link into b+1, a−1, w, b−1, a+1. So the degree is 5. If a + b = 4k − 1, the squares (a−1,b), (a,b), (a,b−1) are in stripe k; the cone and two exchanges turn their part into a−1, b+1, w_k, a+1, b−1; the square (a−1,b−1) is in stripe k − 1 with sum 4(k−1) + 1, ab is its edge g, and one tetrahedron is left: degree 5 again. There are 2n² − 3n pairs of the first and 2n² − 2n of the second kind; an omitted square changes at most three of them. So at least 4n² − 5n − 3(2n − 1) pairs have degree 5. In S′ only edges of T change their degree, at most 3n − 6. So E3(S) ≥ E3(S′) + 4n² − 8n and Odd(S) ≥ Odd(S′) + 8n² − 19n. Sum over n = n₀, 5n₀, …, 5^{t−1}n₀: Σn² = (V² − n₀²)/24 and Σn = (V − n₀)/4. ∎

*Exact check by a program written from this text:* (n₀,t) = (5,1), (5,2), (5,3): V = 25, 125, 625 with 265, 7,565, 194,065 tetrahedra, E3 = 89, 2,510, 64,611 and Odd = 180, 5,044, 129,368. Each complex was proved to be a sphere one by one (shrinking to a point, or reduction to the surface of a simplex by exchanges).

## 12. Two examples above the cyclic value, and covers of the 600-cell

**Example 12.1 (EXACT; three programs, and again from this text while it was written).** There is a shape with V = 16, E = 114, F = 98 and a vertex map of degree 23; the largest degree on the cyclic shape with 16 corners is 21. Let r(x₁,x₂,x₃,x₄) = (x₂,−x₁,−x₃,−x₄), a map of order 4. The 16 corners are r^j(a) and their vectors r^j(c), j = 0, 1, 2, 3, for the four pairs (a; c): (−1193, 327, 1598, −682; −224, −1000, 40, 545), (362, −1254, −1845, −1533; 618, 833, 1000, 573), (190, 1226, −1645, 256; 1000, 174, −411, 816), (−1065, 588, 902, −1214; 188, 500, −1000, −607). 90 tetrahedra have one sign and 8 the other; 68 edges do not have degree 4.

**Theorem 12.2 (ONE READER, own exact certificate for all p).** For every p ≥ 1 there is a shape with V = 100p² + 20p, E = 700p² + 20p, F = 600p² and a vertex map with all tetrahedra of one sign and degree 191p². So 4d = E + 64p² − 20p, and an inequality 4|d| ≤ E + bV + const for all shapes needs b ≥ 0.64.
*Proof.* *Construction.* Take two orthogonal decagons of the 600-cell; the other 100 corners lie on two tori of 50. In ℝ⁴ = ℂ² with points (z,w) let a corner have the angles (A,B), all multiples of π/10. Its lifts are placed at the angles ((A + 2πk)/p, (B + 2πl)/p), with the radii (|z|,|w|) = (6/5, 0), (1, 1/2), (1/2, 1), (0, 6/5) on the four layers. The tetrahedra are the lifts of those of the 600-cell.
*Local conditions.* With t = π/(10p), the determinant of each tetrahedron and the determinant that decides on which side of a tetrahedron the fifth corner of a neighbouring one lies are rational combinations of cos(jt), j ≤ 10. Up to equality there are 4 of the first and 6 of the second kind. Write each as a polynomial in cos t, divide by the power of 1 − cos t it contains, and count roots by Sturm's rule on [0.95, 1], which contains cos t for all p ≥ 1: there are none, and all values are positive. So for every p all tetrahedra are positively oriented and every triangle is strictly convex.
*Global.* In a tetrahedron the angles of w, where w ≠ 0, lie in an interval shorter than π/p. So a point of the surface with w = 0 lies on the 10p-gon in the plane w = 0, which goes round once; around an edge of it the angle of w increases by 2π in total. So the radial projection of the complex to the 3-sphere has degree 1, and as all tetrahedra are positive it is a homeomorphism. The surface is star-shaped and locally convex, so it is the surface of a convex polytope with exactly these facets.
*Degree.* Send each corner to its image under √5 → −√5 in the coordinates of the 600-cell. On the 600-cell all 600 determinants have one sign and the degree is 191; each tetrahedron has p² lifts with the same vectors. ∎ (Full exact hulls were computed for p = 1, 2, 3, 4.)

## 13. Maps with a circle symmetry, and systems of polygons

**Theorem 13.1 (ONE READER).** Let K be a closed oriented triangulated 3-manifold, for example the surface of a shape, and τ a simplicial orientation-preserving symmetry of order n ≥ 3 that acts freely on the corners through ℤ_n. Let the vertex map satisfy f(τx) = f(x)·e^{2πik/n} (Hopf action on S³). Write each orbit of corners as i₀, …, i_{n−1}. Let X be the number of tetrahedra that are neither of the form {i_s, i_{s+1}, j_t, j_{t+1}} with i ≠ j (*join*) nor {a_s, a_{s+1}, a_t, a_{t+1}} in one orbit. Then 4|d| ≤ F + (7/3)X = E − V + (7/3)X.
*Proof.* *(a) Strips.* A join tetrahedron has the shift δ = t − s mod n; with one all n of the same shift are present. For a pair of orbits let the shifts present form cyclic intervals (*strips*), and let σ be the number of all strips that are not a full circle. If δ + 1 is missing, the neighbour across each of 2n triangles contains i_s, j_t, j_{t+1} (or the mirror) and a corner that is not i_{s±1}, so it is counted in X. A strip has two ends, so 4nσ ≤ 4X, nσ ≤ X. Along a strip the tetrahedra are coherently oriented.
*(b) Volumes.* d is the sum over tetrahedra of sign times volume fraction of the image. Let α = 2πk/n, |k| < n/2. Tetrahedra in one orbit have their images on one great circle: volume 0. Those counted in X: at most 1/2 each.
*(c) Density.* Take two Hopf fibres at base distance ϑ with unit points u(θ), v(φ). In coordinates y = ru(θ) + sv(φ) the Jacobian is rs·sin²(ϑ/2), and ⟨u,v⟩ = cos(ϑ/2)cos(θ − φ + c). With Gaussian measure the volume fraction of the cone over arcs A, B is the integral over A × B of a density ≥ 0 that depends only on θ − φ and has integral 1 over the torus: (1/4π²)Σ_m κ_m e^{im(θ−φ)} with κ₀ = 1, |κ_m| ≤ 1.
*(d) One strip.* The tetrahedron of shift δ has volume fraction (k/n)² + (1/4π²)Σ_{m≠0} κ_m(4sin²(mα/2)/m²)e^{im(δα + c′)}. The shift moves the phase by α, the arc length, so the sum over ω consecutive shifts telescopes: |Σe^{imδα}| = |sin(ωmα/2)/sin(mα/2)|. So the sum differs from ω(k/n)² by at most (1/4π²)·2Σ_{m≥1}(4/m²)|sin(mα/2)| ≤ (2/π²)(π²/6) = 1/3. For a full circle the error is 0.
*(e) Count.* A strip of width ω contributes at most n(ω/4 + 1/3). With J join tetrahedra, 4|d| ≤ J + (4/3)σn + 2X ≤ J + (10/3)X ≤ F + (7/3)X. ∎

**Proposition 13.2 (one system of disjoint cycles; ONE READER).** Let S be a graph on the V corners with at most two edges at each corner, and X the number of tetrahedra of a shape that are not the union of two disjoint edges of S. Then
(i) X ≥ 2(λ − V), λ = largest number of triangles of K no two of which share an edge;
(ii) the number β of edges of degree not 4 is at most 2V + 6X (sharp for cyclic shapes);
(iii) X ≥ F − ½(sum of the V largest edge degrees).
*Proof.* (i) S has at most V edges, so at most V of the λ triangles contain an edge of S. Any three corners of a tetrahedron {a,a′,b,b′} with aa′, bb′ in S contain one of them. So a triangle without an edge of S lies in two tetrahedra that are counted in X; each such tetrahedron serves one triangle only. (ii) Let bc be an edge not in S and in no tetrahedron counted in X. Every tetrahedron at bc is {b,c,b′,c′} with bb′, cc′ in S. So the link of bc is a cycle between N_S(b) and N_S(c), each of size at most 2. If they are disjoint, the cycle has length 4. If they share a corner x, then b, c are the two S-neighbours of x: at most V pairs. The remaining edges are in S (at most V) or in a tetrahedron counted in X (at most 6X). (iii) Each tetrahedron not counted in X contains two edges of S. ∎
So a system with X = o(V²) on every shape with order V² tetrahedra would already show, by (i), that such shapes have only o(V²) triangles no two of which share an edge. That is open. (On one sewn shape with 240 corners, (iii) gives X ≥ 0.32F. EXACT.)

## 14. Joins of two polygons

**Proposition 14.1 (ONE READER for the bound; the lower example was written for this text and read by one reader, checked exactly for n = 3, 5, 7, 9).** Let the surface of P be the join of an m-gon and an n-gon, V = m + n. Then |d| ≤ mn/4 ≤ V²/16 for every vertex map, and (V − 2)²/16 is reached for V = 2n, n odd.
*Proof.* The tetrahedra are {a_i, a_{i+1}, b_j, b_{j+1}}. Move the vectors a little so that they are in general position; the degree does not change. Then d is exactly the double sum that the two-polygon theorem of Paper 2 bounds by mn/4. For the example send the corners of the first n-gon to the points e^{2πi·wj/n} of the plane ℂ × 0 and those of the second to the same points of 0 × ℂ, w = (n − 1)/2. Every tetrahedron has independent images. The two polygons wind w times, and a join of two maps of circles has the product of the winding numbers as its degree: d = w² = (n − 1)²/4 = (V − 2)²/16. ∎ 

## 15. Flat groups of corners cost missing pairs

**Lemma 15.1 (TWO READERS).** Let B, |B| ≥ 3, be the corners of P in a hyperplane H. At most 3|B| − 6 pairs of B are joined. So if M ≤ ηV², every hyperplane contains at most (2η)^{1/2}V + 4 corners.
*Proof.* Let bb′ be an edge of P and y an affine function ≥ 0 on P that vanishes on P exactly on bb′. Restricted to P ∩ H, a convex polytope of dimension at most 3, it vanishes exactly on bb′. So bb′ is an edge of P ∩ H. The graph of a polytope of dimension at most 3 is planar. ∎

**Proposition 15.2 (TWO READERS).** Let A, A′, B be disjoint groups of corners, each in a hyperplane, and let K contain N triangles with one corner in each group, no two of them with a common edge. Then M ≥ (3/2)N − (7/2)V. If only A and A′ lie in hyperplanes, M ≥ N − (7/2)V.
*Proof.* All pairs are different, so N ≤ |A||A′|, |A||B|, |A′||B|. By Lemma 15.1 a flat group of size m has at least m²/2 − 7m/2 missing pairs. Now |A|² + |A′|² + |B|² ≥ 3N, and |A|² + |A′|² ≥ 2N. ∎ (In this section the shape is not assumed to have its corners in general position.)

## 16. What Lean covers

Lean 4 (version 4.37.1, with Mathlib v4.37.1), only the three standard axioms (propext, Classical.choice, Quot.sound).

- *Exact scope of the first set of files* (`Bounds.lean`, `RowT.lean`, `RowO.lean`, `Corollaries.lean`, `BestSums.lean`, `ClosedSurface2.lean`, `SmallShapes.lean`). The bounds (1) to (9), the six inequalities of Proposition 1.8, Proposition 1.9, Proposition 1.11 (there Euler's relation E = F + V is a hypothesis; for closed 3-manifolds it is a standard fact), and Corollary 1.10 without its statement on min(p,q). Hypotheses: the corners of the polytope and the vectors are in general position (no five corners on a hyperplane, any four vectors independent). The degree is defined as a signed count at a general point; Lean proves that the count is the same at every general point.
- *Exact scope of the second set* (`RowFc.lean`). The bound (12) and the row (Fc), only for shapes in which all pairs of corners are joined (V ≥ 5), under the same conditions, through a proof of Lemma 2.6 in that case.
- *Who read it.* A second AI instance read the definitions of the first set, rebuilt the files, and tested the definitions on concrete shapes (each bound with 2|d| in place of |d| fails there). Another reader rebuilt both sets from source and replayed them with Lean's separate checker (a planted false theorem was rejected). No human has checked the definitions.
- *On paper only.* That this signed count is the topological degree; that shapes and maps can be moved into general position without changing the surface or the degree; Bihan's passage from systems of equations to vertex maps; min(p,q) and E6 in the corollaries; the bounds (10) and (11), Lemma 2.7, Proposition 2.5; all of sections 3 to 15 (but a summed form of (I1) is checked with Proposition 1.11, and for shapes with all edges present the exact price formula is checked with Addendum 51).

## 17. What is quoted, credit, literature, checks, files

**Quoted theorems.**
- J. W. Alexander, On the subdivision of 3-space by a polyhedron (1924): a polyhedral 2-sphere in the 3-sphere bounds two balls. Proposition 2.5.
- D. W. Barnette, A proof of the lower bound conjecture for convex polytopes, Pacific J. Math. 46 (1973), 349-354. Lemma 2.7.
- D. Gale's evenness rule for the facets of cyclic polytopes. Theorem 3.5.
- E. Nevo, F. Santos, S. Wilson, Many triangulated odd-dimensional spheres, Math. Ann. 364 (2016), 737-762, doi:10.1007/s00208-015-1232-x, Lemma 4.1(3) and section 4.3. Theorem 11.1.
- I. Shemer's sewing, quoted from A. Padrol, and from Trelford and Vigh (the original was not opened): existence of the point x, Theorem 4.6 there. Section 9.
- Two-polygon theorem: Paper 2, hexagon:2612.06868v1. Proposition 14.1.
- Theorem M: note n4-bounds in this repository; the grid theorem and the rule near 1/6: [Addendum 50](../n4-one-sixth-all-shapes/README.md). Sections 6, 9, 10.
- F. Bihan, arXiv:2610.29808, Theorem A and Lemma 3.1: the passage from systems of equations to vertex maps.

**Credit.** The question is Bihan's (arXiv:2610.29808 and arXiv:2611.34336); his proof gives |d| < F/2. That the hole at a corner has no inner edge when all edges are present is due to Perles (unpublished; see Altshuler and Steinberg, J. Combin. Theory Ser. A 15 (1973), 270-287; Bagchi and Datta, Mathematika 59 (2013), 493-496; Novik and Zheng, arXiv:2505.20699, who also treat one missing edge). The counts A_k, their independence of u, the symmetry A_k = A_(4−k) and the relations Σ_v w_v = 4d + A₁ and Σ_e w_e = 6d + 3A₁ + A₂ are not ours: they are equation (3.1) and Corollary 3.2 of A. Hattori and M. Masuda, *Theory of multi-fans*, Osaka J. Math. 40 (2003), 1–68, arXiv math/0106229, in the case of the multi-fan given by the vertex map; (I1) follows from them in one line. The proofs here are written for this setting. They are used in Lemma 1.6, Proposition 1.11, section 3 and section 4. Winding numbers for face numbers: C. W. Lee, DIMACS Ser. 6 (1991), doi 10.1090/dimacs/006/13 (not read by us; known from its zbMATH review and from a thesis). The stripes of Theorem 11.1 and about 0.16·V² edges of degree 3 in 3-spheres are Nevo, Santos and Wilson's; what is added here is the exchange of cones and the step that joins the added corners. The sewing step is Shemer's; what happens to the universal edges is known (Shemer; Trelford and Vigh). The coordinates of the shapes with 10 and 11 corners used for tests are from M. Firsching's list (Math. Program. 166 (2017), 273-295). Found with Claude.

**Literature.** For sections 1, 2 and 11 we searched arXiv, OpenAlex and the web (December 2026) and found no earlier source for the bounds in terms of edge degrees or for 3-spheres with almost all edges and order V² edges of degree 3. For Theorem 4.1 two short web searches found no earlier source. For Theorem 9.1 we found no earlier source for the counts of edge degrees. For Theorem 10.4 there was only a short search (8 web calls); we found no earlier source. MathSciNet, Google Scholar and X were not searched for any of these; in zbMATH only the review of Lee's paper was read. For sections 3, 5 to 8, 10.1 to 10.3, 12 to 15 no literature search has been made; joins, covers and the equator identity use standard tools and may well be known.

**What is not claimed.**
- No constant below 1/6 for all shapes, no proof of (NB), (CR) or 1/8, no positive lower bound B(K) ≥ εV².
- Theorem 11.1 is about spheres that are not known to be convex.
- Theorem 10.4 is for grown shapes only. In general the question of long edges is open.
- Theorem 8.1 does not give an explicit first V.

**Checks.** Readers are fresh sessions of Claude that did not write what they read; codes such as S8 or B194 are only their names. B562 read the places that were changed for the shorter version of this text, published first on 26 December (commit a077a61), and section 6; its repairs are worked in here too. In that version sections 11, 12 and 14 have the numbers 7, 8 and 9, and Proposition 3.7 has the number 3.6.

| section | read by | what was computed |
|---|---|---|
| 1 | S8 (whole proof again), S11 (the additions); Lean: S14, B194 | 15,086 shapes, 779,146 maps, whole numbers, no failure; a program with one wrong sign fails at once |
| 2 | S13 (found and closed one gap in Lemma 2.6) | 22,336 shapes, 191,382 maps |
| 3 | S13, S18; 3.6 and 3.7: B201, B126 | 13,046 shapes, 48,003 maps, 240,015 pairs of map and triangulation; 3.7: 179 maps in all chambers and 9 record maps |
| 4 | S15, S18 | about 6,900 maps on convex shapes |
| 5 | 5.1: S27; 5.2: S29; 5.3: S33. The proofs printed here were written for this text and read by B544 (one gap in 5.3, closed) and, after the repair, 5.3 again by B547 | B(K) for all shapes with 10 and 11 corners; every formula of the section also by `check_formulas.py` |
| 6 | B189 | sign model decided by two programs; 1,355 real edges |
| 7 | B281, B422; 7.4: B437 | 316 and 11,367 shapes; finite step in three encodings |
| 8 | B437 | every even V from 18 to 82, two programs |
| 9 | 9.1: one reader; 9.2: B128 | 60 random sewing chains (first form of the count) |
| 10 | B260, B435; 10.4: B261, B435 (the proof of 10.3 printed here is shorter than theirs; read by B544) | 80,865 pairs with all edges, 115,478 with missing pairs; 49 grown shapes |
| 11 | S13; repaired count by one further reader | 18 spheres, up to 625 corners |
| 12 | B128 | exact hulls p = 1 to 4; all 1,820 quadruples for V = 16 |
| 13 | B196 | 468 pairs of shape and map |
| 14 | B201, B213 (the small movement of the vectors); the example: B544 | the example by `check_formulas.py` |
| 15 | B200 and one earlier reader | |

**Files.** `check_formulas.py` with `check_formulas.log`: an exact program written for this text; it tests the formulas of 3.4, 3.6, 5.1 to 5.3 and 10.3 and the example of 14.1. `code/corner-removal/` (section 7), `data/S-P904-*.json` (section 8), `proofs/P651.md` (sections 9.2 and 12). Lean files: [../lean-n4-all-shapes/](../lean-n4-all-shapes/README.md). Reports of the readers: [../reviews-addenda-50-55/](../reviews-addenda-50-55/README.md); the readers of the oldest results (B126, B128) have none of their own there, B128's is part of `proofs/P651.md`.
