# Many straight spheres on one set of rays, and one point set with many triangulations (Addendum 52)

> **Status.** Written on 25 December 2026 and revised on 26 December. It was read by sessions of Claude that did not write it, last by B562; their repairs are worked in; the last small repairs have been read only by the session that put them in (section 12).
>
> **Who did this and who checked it.** The statements, proofs, programs and reviews are the work of Claude (Anthropic), working with Laughing Bear. All readers were Claude too. No human has checked this work, and it is not peer-reviewed.
>
> **Lean.** Theorem 1 is proved in Lean 4 as a statement about complete simplicial fans, with no assumption left. That cutting such a fan with a small sphere gives a triangulated 3-sphere is a standard fact; it is not in Lean. Theorems 2 and 3 are **not** checked in Lean. The exact Lean statements and what stays on paper are in section 7.

## Plain-language summary

A *straight sphere* is a set of pointed cones with flat sides in 4-space, each spanned by four rays, which fill all directions around the centre exactly once. Every convex shape whose corners lie in general position gives one: look at its surface from a point inside. But not every straight sphere comes from a convex shape.

**What was shown.**

1. There are very many straight spheres with V corners: at least 2 to the power (3/64 − o(1))·V², all on one set of V rays.
2. By looking at these spheres from inside one gets sets of n points in ordinary 3-space that can be cut into tetrahedra in at least 2^(cn²) ways, for a fixed c > 0.
3. The number of pieces on both sides of every flat cut (their Euler number) tells convex shapes and straight spheres apart: if all cuts look right, the sphere is the surface of a convex shape; if only the cuts through one common point look right, it is a straight sphere.

**What it does not say.** It changes nothing in the bounds for the degree in the other addenda, and it does not say that these spheres are surfaces of convex shapes.

## 1. Setting and words

**Marks.** LEAN = proved in Lean 4. ONE READER, TWO READERS, THREE READERS = the proof was derived again by so many sessions of Claude that did not write it. EXACT = tested or computed by a program with whole numbers or fractions. SEARCH = found by a search, without a proof that nothing else exists.

- A *cone* here is the set of all sums λ₁x₁ + … + λ_r x_r with λ_i ≥ 0, for linearly independent vectors x₁, …, x_r (r ≤ 4) in 4-space ℝ⁴. A *complete simplicial fan* in ℝ⁴ is a finite set of such cones that covers ℝ⁴ and in which any two cones meet in a common face. We always choose one vector on every ray; these vectors are the *corners*. Cones over 2, 3, 4 corners are called *edges*, *triangles*, *tetrahedra*.
- Cut a complete simplicial fan with a small sphere around 0. The result is a triangulated 3-sphere. We call it a **straight sphere**. In print it is called a geodesic, star-convex or star-shaped sphere.
- V (or n) is the number of corners.
- We write det for the determinant of four vectors in the order given. A tetrahedron with ordered corners is *positive* if its determinant is positive.
- *Chains.* We use formal sums of ordered simplices with whole-number coefficients. ∂ is the usual border map, and a∗t is the simplex t with the corner a put in front. Then ∂(a∗t) = t − a∗∂t.

## 2. The corners

The points A, B, C below are those of Pak (hexagon:2612.06757).

Fix whole numbers m ≥ 5, M ≥ 1 and put q = 4(M + m), so q ≥ 16. Coordinates of ℝ⁴ are (w, s, x, z). For 1 ≤ j, k ≤ m and whole numbers i, also negative ones, put

- B_j = (1, −P_j, 0, b_j), with P_j = M + j and b_j = q^(2j−1);
- C_k = (1, R_k, c_k, 0), with R_k = M + k and c_k = q^(2k);
- A_i = (0, 0, 1, a_i), with a_i = q^(2i);
- p = (1, 0, q², q) = (1, 0, c₁, b₁), and **o = −p**.

The formulas for B_j and C_k are also used for the indices 0 and m + 1. We use all the time: 2 ≤ P_j, R_k ≤ q/4, so 4 ≤ P_j + R_k ≤ q/2; b_(j+1) = q²b_j; c_(k+1) = q²c_k; a_i c_k = q^(2(i+k)).

**Cells.** For 1 ≤ j, k ≤ m − 1 the *cell* Q(j,k) is the tetrahedron B_j B_(j+1) C_k C_(k+1). Its *number* is e = j − k. Think of the cells as squares of a chess board, k to the right and j upwards. The triangle B_jB_(j+1)C_k lies between Q(j,k−1) on the left and Q(j,k) on the right. The triangle C_kC_(k+1)B_j lies between Q(j,k) above and Q(j−1,k) below.

All cells are positive. With b = b_j, b′ = b_(j+1), c = c_k, c′ = c_(k+1), P = P_j, R = R_k:

det(B_j, B_(j+1), C_k, C_(k+1)) = −b(c′ − c) + (b′ − b)[(P + R)(c′ − c) − c] > 0,

because b′ − b = (q² − 1)b, c ≤ c′ − c and P + R ≥ 4.

**Stripes.** Every cell gets a whole number i, its *stripe*.

**The stripe rule:** i = 3⌊e/3⌋, with one exception. A cell with e ≡ 2 mod 3 is a *switch cell*. It goes to stripe e − 2 or to stripe e + 1. For j = 1 it goes to e + 1. For 2 ≤ j, k ≤ m − 2 the choice is **free**. In all other cases it goes to e − 2.

S_i is the set of all cells of stripe i. Cutting a board of tetrahedra into diagonal stripes and joining every stripe to one corner is the method of Nevo, Santos and Wilson.

## 3. The sphere is straight (four lemmas)

*Tag: TWO READERS (B340, B341), read again by two more (B424, B425). In Lean only Theorem 1 is a statement; its proof there follows Lemmas 1 to 3 and replaces Lemmas 4 and 5 by other steps (section 7).*

### Lemma 1 (sides)

(a) Let t = B_jB_(j+1)C_k and d = j − k. With respect to the hyperplane of t, A_i is on the side of C_(k−1) if d ≤ i − 1, and on the side of C_(k+1) if d ≥ i.

(b) Let t = C_kC_(k+1)B_j and d = j − k. Then A_i is on the side of B_(j+1) if d ≤ i + 1, and on the side of B_(j−1) if d ≥ i + 2.

**Proof.** (a) Let F(v) = det(v, B_j, B_(j+1), C_k). Expansion gives F(0,1,0,0) = c(b′ − b), F(0,0,1,0) = b − (b′ − b)(P + R), F(0,0,0,1) = c. Since F(C_k) = 0,

- F(C_(k+1)) = F(0, 1, c′ − c, 0) = c(b′ − b)[2 − (q² − 1)(P + R)] < 0,
- F(C_(k−1)) = −c(b′ − b)[1 + q⁻² − (1 − q⁻²)(P + R)] > 0,
- F(A_i) = b − (b′ − b)(P + R) + a_i c.

If d ≤ i − 1, then a_i c = q^(2(i+k)) ≥ q^(2j+2) = q·b′ > (P + R)(b′ − b), so F(A_i) > 0. If d ≥ i, then a_i c ≤ q^(2j) = qb and b + qb < 4(q² − 1)b, so F(A_i) < 0.

(b) Let G(v) = det(v, C_k, C_(k+1), B_j). Then G(0,1,0,0) = −b(c′ − c), G(0,0,1,0) = b, G(0,0,0,1) = c − (c′ − c)(P + R), so

- G(B_(j+1)) = b(c′ − c)[2 − (q² − 1)(P + R)] < 0,
- G(B_(j−1)) = b(c′ − c)[−1 − q⁻² + (1 − q⁻²)(P + R)] > 0,
- G(A_i) = b + a_i[c − (c′ − c)(P + R)].

If d ≤ i + 1, then b = q^(2j−1) ≤ q·a_i c and G(A_i) < 0. If d ≥ i + 2, then b ≥ q·a_i c′ > (P + R)a_i(c′ − c) and G(A_i) > 0. ∎

Let t be a triangle on the border of S_i. Call t **far** (for S_i) if A_i is on the same side of the hyperplane of t as the cell of S_i at t. Otherwise call it **near**.

### Lemma 2 (far and near)

(a) A triangle between two different stripes is far for both. (b) All triangles on the left side (B_jB_(j+1)C₁) and on the bottom side (C_kC_(k+1)B₁) of the board are far. (c) On the right side, the triangle B_jB_(j+1)C_m belongs to the cell of number e = j − m + 1. It is near exactly if e > i, where i is the stripe of that cell. (d) On the top side, C_kC_(k+1)B_m belongs to the cell of number e = m − 1 − k. It is near exactly if e = i.

**Proof.** By Lemma 1, for B_jB_(j+1)C_k with d = j − k: the triangle is far for the stripe i₁ of the left cell (number d + 1) iff d ≤ i₁ − 1, and far for the stripe i₂ of the right cell (number d) iff d ≥ i₂. For C_kC_(k+1)B_j: it is far for the stripe i₁ of the upper cell (number d) iff d ≤ i₁ + 1, and for the stripe i₂ of the lower cell (number d − 1) iff d ≥ i₂ + 2.

(a) *First case* (numbers mod 3). d ≡ 0: both stripes are d. d ≡ 1: i₂ = d − 1, and i₁ is d − 1 (equal) or d + 2. d ≡ 2: i₁ = d + 1, and i₂ is d + 1 (equal) or d − 2. *Second case.* d ≡ 0: i₁ = d, and i₂ is d − 3 or d (equal). d ≡ 1: both are d − 1. d ≡ 2: i₂ = d − 2, and i₁ is d − 2 (equal) or d + 1. Whenever the stripes differ, the conditions hold.

(b) Left side: d = j − 1 ≥ i is needed for the cell Q(j,1) of number d. It can fail only for a switch cell with k = 1 that is sent to e + 1. Such a cell has j = 1, so e = 0, and then it is not a switch cell. Bottom side: e = 1 − k ≤ i + 1 is needed. It can fail only for i = e − 2, which is excluded for j = 1.

(c) Here d = e − 1, and far means e − 1 ≤ i − 1. (d) Here d = e + 1, and far means e + 1 ≥ i + 2. So near means e ≤ i. The case e = i − 1 would be a cell with j = m − 1 that is sent to e + 1. This does not occur, since m − 1 ≥ 2 and such cells are not free. ∎

### The complex K

Let S_i also denote the sum of its cells, all positive, and J = Σ S_i. Let N_i be the near part of ∂S_i and D_i = ∂S_i − N_i the far part. Put

**T = Σ_i A_i∗D_i,  G = ∂T,  K = T − o∗G.**

Since ∂∂S_i = 0 and Σ∂S_i = ∂J, we have G = ∂J − Σ N_i + Σ A_i∗∂N_i. Also ∂K = 0. All tetrahedra of T are positive, because "far" says that A_i is on the side of the cell. The surface G consists of

- (G1) the left and bottom triangles, (G2) the far right triangles, (G3) the far top triangles, (G4) the triangles of A_i∗∂N_i.

### Lemma 3

All tetrahedra of p∗G are positive. So all tetrahedra of −o∗G are positive.

**Proof.** For (G1) to (G3) the claim says that p is on the side of the cell at t. F and G(·) are the functions of Lemma 1.

*(G1)* p = C₁ + (0, −R₁, 0, b₁) gives F(p) = c₁(b₁ − R₁(b′ − b)) < 0, the side of C₂. And p = B₁ + (0, P₁, c₁, 0) gives G(p) = b₁(c₁ − P₁(c′ − c)) < 0, the side of B₂.

*(G2)* Here k = m, c = c_m ≥ q²c₁, and p − C_m = (0, −R, c₁ − c, b₁). So F(p) = (b′ − b)[Pc − (P + R)c₁] − (c − c₁)b + b₁c > (3/2)(b′ − b)c − bc > 0, the side of C_(m−1). (We used P ≥ 2 and (P + R)c₁ ≤ c/(2q).)

*(G3)* Here j = m, b = b_m ≥ q²b₁, and p − B_m = (0, P, c₁, b₁ − b). In the same way G(p) = (c′ − c)[Rb − (P + R)b₁] − (b − b₁)c + c₁b > (3/2)(c′ − c)b − bc > 0, the side of B_(m−1).

*(G4)* For an edge r of ∂N_i we have p∗(A_i∗r) = −A_i∗(p∗r), and A_i∗t is negative for every triangle t of N_i. So we must show: seen from A_i, the point p lies strictly inside N_i. Project along A_i and use the plane w = 1 with coordinates (s, f), f = z − a_i x. Then B_j becomes (−P_j, b_j), C_k becomes (R_k, −a_i c_k), and p becomes (0, f₀) with f₀ = q − q^(2i+2).

*Right side.* If no triangle there is near, nothing is to be shown. Otherwise, by Lemma 2(c), N_i is the fan of triangles from C_m over the path B_j, …, B_j′ with j = m + i, where j′ = j + 2 (numbers e = i + 1, i + 2). On this side e ≤ 0, so i ≤ −1. Since i is a multiple of 3, i ≤ −3. Both cells of the fan are there: if the cell of number i + 1 exists, so does that of number i + 2 ≤ −1. It has j ≥ 2 and is sent to stripe i. (A cell of number i + 2 with j = 1 is sent to i + 3, so it is not in S_i.)

The segment B_lC_m meets the line s = 0 at height h_l = (R_m b_l − P_l a_i c_m)/(P_l + R_m). Since a_i c_m = q·b_j, P_l ≥ 2 and R_m ≤ q/4, we get h_j < 0 < f₀. For l > j we have b_l ≥ q·a_i c_m, and a_i c_m ≥ q², so h_l ≥ (2q − q/4)a_i c_m/(q/2) ≥ 3q² > q > f₀. So p lies between the two outer segments B_jC_m and B_j′C_m. Further h_(j+1) < b_(j+1), while h_(j+2) ≥ (2q² − 1/4)b_(j+1)/(q/2) > b_(j+1). So the heights grow with l, and the triangles of the fan meet s = 0 in consecutive intervals. The line through B_l and B_(l+1) (l ≥ j) has height b_l − P_l(b_(l+1) − b_l) < 0 < f₀ at s = 0. At s = R_m it has height b_l − (P_l + R_m)(b_(l+1) − b_l) < −q·b_l ≤ −a_i c_m. So p and C_m are both above it.

*Top side.* By Lemma 2(d), N_i is the one triangle C_kC_(k+1)B_m with k = m − 1 − i, 0 ≤ i ≤ m − 2. Then a_i c_k = q^(2m−2) and b_m = q^(2m−1). At s = 0 the segment B_mC_k has height at least (2q − q/4)q^(2m−2)/(q/2) ≥ 3q² > f₀. The segment B_mC_(k+1) has height at most (q/4 − 2q)q^(2m−1)/(q/2) ≤ −3q^(2m−1) < f₀. The line C_kC_(k+1) has height q^(2m−2)(R_k(q² − 1) − 1) > q ≥ f₀ at s = 0, and height q^(2m−2)((R_k + P_m)(q² − 1) − 1) > b_m at s = −P_m. So p and B_m are both below it. ∎

### Lemma 4

Some vector that lies in no cone of dimension 3 or less lies in exactly one cone of K.

**Proof.** All corners except o have w ≥ 0, and w(o) = −1. So for small ε > 0 a vector o + εu lies only in cones over o∗t with t in G, namely for those t for which u lies in the cone of t plus the line ℝp. We take u near B₁ + C₁, and ask for which t the vector B₁ + C₁ itself lies there.

The functions X = x − c₁w, Z = z − b₁w and s are 0 at p. The values (X, Z, s) are (−c₁, b_j − b₁, −P_j) at B_j, (c_k − c₁, −b₁, R_k) at C_k, (1, a_i, 0) at A_i, and (−c₁, −b₁, 0) at B₁ + C₁ (note P₁ = R₁). Let λ ≥ 0 be the coefficients on t, and L_B, L_C the sums over the B's and over the C's.

If B₁ is not in t, the equation for Z gives b₁(L_C − 1) ≥ (q² − 1)b₁L_B, so L_C ≥ 1 + (q² − 1)L_B. But the equation for s gives 2L_C ≤ (q/4)L_B, a contradiction. In the same way, from the equation for X, C₁ is in t.

If the third corner of t is B_j, j ≥ 2: X gives L_B = 1, Z gives λ_(C₁) = 1 + λ_(B_j)(q^(2j−2) − 1), and s gives λ_(B_j)(j − 1) = P₁λ_(B_j)(q^(2j−2) − 1). So λ_(B_j) = 0. The case C_k is the same. If the third corner is A_i: s gives λ_(B₁) = λ_(C₁), and X and Z give λ_(A_i)/c₁ = λ_(A_i)a_i/b₁. Since b₁/c₁ = q⁻¹ and a_i is an even power of q, λ_(A_i) = 0.

So B₁ + C₁ lies only on the edge B₁C₁. The triangles of G with this edge are B₁B₂C₁ and C₁C₂B₁. (Those of (G2) contain no C but C_m, those of (G3) no B but B_m. A triangle of (G4) that has a B and a C has B_m or C_m among them, and m ≥ 3.) G is a closed surface and both triangles are positive as seen from p, so they lie on opposite sides of the edge. A general vector u near B₁ + C₁ is in exactly one of them. ∎

### Lemma 5

K is a straight sphere: its cones have disjoint insides, fill ℝ⁴, and meet in common faces.

**Proof.** The tetrahedra of K are pairwise different, each has coefficient 1, and all are positive. K is closed (∂K = 0). So the number of cones over a general vector is the degree of the map from K to the sphere of directions. It is the same for all general vectors, and by Lemma 4 it is 1.

Suppose two different points x, y of the abstract complex have the same direction. The link of x is a closed, non-empty chain of positive triangles. So the cones at x cover a full neighbourhood of this direction, and the same holds for y. No tetrahedron contains both x and y, because on one tetrahedron the map to directions is one-to-one. So general directions near by are covered twice, a contradiction. Hence the map from the complex to the sphere of directions is one-to-one and onto. ∎

*Which corners are used.* All B_j and C_k are corners of K, because the left and bottom triangles are far and lie in the D_i. The corner o is used because G ≠ 0. Every A_i with S_i not empty is used: N_i is empty or a disc with a border, so D_i ≠ 0. All signs are strict, so the corners may be moved a little into general position.

## 4. Theorem 1: many straight spheres on one set of rays

**Theorem 1.** For every ε > 0 and all large n there are n rays in ℝ⁴ and at least 2^((3/64 − ε)n²) straight spheres, each using exactly these n rays, no two of them equal up to a change of names of the corners.

*Tag: LEAN (including "one set of rays"; again for complete simplicial fans, the step to 3-spheres is on paper only). FOUR READERS (B340, B341, B424, B425). EXACT by three programs, m ≤ 13; for m = 6, 7, 8 all 8, 32, 256 choices are different even without names.*

**Proof.** Let N = m − 3. The free cells are the cells of an N × N board in one diagonal class mod 3, so there are at least (N² − 1)/3 of them. There are at most (2m − 3)/3 + 3 stripes, so the number of corners is at most (8/3)m + 3.

*Different choices give different labelled complexes.* Let Q(j,k) be free, with number e. The edge B_jC_(k+1) belongs to the four cells Q(j,k), Q(j,k+1), Q(j−1,k), Q(j−1,k+1), with numbers e, e − 1, e − 1, e − 2. The last three have stripe e − 2. If Q(j,k) has stripe e − 2 too, then no triangle at B_jC_(k+1) lies in any ∂S_i, and B_jC_(k+1) is not an edge of K. If Q(j,k) has stripe e + 1, then the triangle B_jB_(j+1)C_(k+1) lies between two stripes and is far for both. So B_jC_(k+1) is an edge of T and of K.

*The corners are the same for all choices.* A free cell Q(j,k) goes to stripe e + 1 or e − 2. Both stripes contain cells that are never switched: Q(j,k−1) has number e + 1, and Q(j,k+1) has number e − 1 and stripe e − 2.

So one set of rays carries at least 2^((N²−1)/3) different fans. Each type up to names occurs at most n! = 2^(O(n log n)) times. Since m ≥ (3/8)(n − 3), the exponent is at least (3/64 − o(1))n². For the sizes in between take the largest m for which the sphere has at most n corners. Then (8/3)(m + 1) + 3 > n, so m ≥ (3/8)n − O(1). Add the missing corners one after another inside tetrahedra that are the same for all choices, for example inside o∗t with t in (G1), and cut into four each time. Taking these named corners away gives the old complex back, so different labelled complexes stay different. ∎

**Compared with what is in print.** Nevo, Santos and Wilson have at least 2^(Ω(n^(3/2))) straight 3-spheres with n corners and quote the upper bound 2^(O(n²)). With that upper bound (from the literature, not checked by us in full) Theorem 1 gives the order n² for the logarithm of the number. They also ask whether log g_d(n)/log s_d(n) tends to zero for fixed d, where g_d and s_d count the straight and all triangulated spheres. For d = 3 Theorem 1 gives only that this quotient is at least of order 1/log n. It does not answer the question.

## 5. Theorem 2: one point set in 3-space with 2^(cn²) triangulations

A *triangulation* of a finite set X in ℝ³ is a set of tetrahedra with corners in X that fill the convex hull of X and meet only in common faces.

**Theorem 2.** There is a constant c > 0 such that for all large n some set of n points in ℝ³ has at least 2^(cn²) triangulations that use every point. (c = 8·10⁻⁶ will do.)

*Tag: TWO READERS (B424, B425). EXACT by three separately written programs, m from 5 to 16. **Not checked in Lean.***

A triangulation of points in ℝ³ is fixed by its edges (Dey; De Loera, Rambau, Santos), so there are at most 2^(n(n−1)/2). So the order n² of the exponent is the right one. Nevo, Santos and Wilson (Corollary 4.11) have one set of N points with at least 2^((4−ε)(N/3)^(3/2)) triangulations.

### Lemma 6 (closing lemma)

Let G be a triangulated surface in ℝ³ with g corners that is star-shaped around a point p: every ray from p meets G in exactly one point, and p lies in no plane of a triangle of G. Then the space between G and some octahedron around G can be cut into tetrahedra that meet only in common faces, with at most 72g corners besides those of G, and with exactly the triangles of G on the inner side.

**Proof.** Let p = 0. A surface that is star-shaped around 0 is a triangulation of the sphere of directions together with a height for each corner.

*Step 1, a layer.* Take three lines through 0 in general position as axes. No corner of G lies on a coordinate plane and no axis meets an edge. Cut the surface 2G along the three coordinate planes. Every edge of 2G is cut in at most 3 points, and the six half-axes give 6 points inside triangles. The pieces are flat convex polygons, each in one closed octant. Cut them into triangles without further points. The resulting surface S has at most N = g + 3(3g − 6) + 6 = 10g − 12 corners.

For a triangle t of G the space between t and 2t is the convex prism conv(t ∪ 2t). Cut its side with corners u, v, 2u, 2v (u before v in a fixed order) into the triangles u x x′, where x, x′ are neighbours on the cut edge from 2u to 2v, and the triangle u, v, 2v. Join an inner point of the prism to all its border triangles. This uses N + (2g − 4) added points.

In S the three coordinate circles of directions are unions of edges, so every triangle lies in one closed octant. This stays true below.

*Raising a corner.* Replace u by λu, λ > 1, and add the tetrahedra u, λu, x, y for all triangles uxy at u. They fill the space between the old and the raised surface.

*Step 2, removing a corner.* Let v be a corner of the present surface that is not on an axis, and u₁, …, u_k its neighbours in circular order.

If v is on no coordinate plane, all triangles at v lie in one closed octant. In a central projection of this octant they form a simple polygon with corners u₁, …, u_k (straight corners are allowed). It can be cut by diagonals into triangles, none of them flat: cut the polygon of the true corners first; a straight corner then lies inside a side of exactly one present triangle and cuts it in two. If v lies on one coordinate plane H, then exactly two neighbours a, b lie on H, v is between them, and H cuts the polygon in two polygons with the common side ab, each in one closed octant. Cut both.

Let Δ be the set of these triangles. For xyz in Δ write v = γ₁x + γ₂y + γ₃z. If γ₁ + γ₂ + γ₃ < 1 for all of them, then v is on the side of 0 of all their planes. If not, raise all u_i beforehand by one common factor larger than all these sums. Then the tetrahedra v∗δ, δ in Δ, fill exactly the space between the triangles at v and Δ. Reason: they are all positive, and their sum has the same border as 0∗Δ − 0∗st(v), where st(v) is the set of triangles at v. These two cones cover general points at most once, so the v∗δ cover at most once and exactly the difference. Replace the triangles at v by Δ. This uses at most k added points. No edge appears twice: two directions in one closed octant are joined by one shortest arc, and the arc ab contained v.

*Count.* The six corners on the axes have degree at least 4. So if the surface has N′ corners, the other N′ − 6 have degree sum at most 6N′ − 12 − 24 = 6(N′ − 6), and one of them has degree at most 6. Remove that one. After at most N − 6 steps, with at most 6(N − 6) ≤ 60g added points, only the six corners on the axes are left. The surface is then an octahedron with one corner on each half-axis, which is convex for all heights. In total there are at most 12g + 60g = 72g added points.

*Common faces.* Let Z be the sum of all tetrahedra constructed, ordered positively, and O the border of the octahedron. Put the picture into the hyperplane w = 1 of ℝ⁴, write 0̄ for (1, 0, 0, 0), and look at the chain 0̄∗G + Z − (−0̄)∗O. It is closed, its tetrahedra are pairwise different and positive, and a general vector lies in exactly one of their cones, because the layers fill the spaces between consecutive surfaces. So the proof of Lemma 5 applies: the tetrahedra meet in common faces. ∎

### Proof of Theorem 2

Take any m ≥ 5.

*(a) G is the same for all choices.* By Lemma 2 the near triangles depend only on cells with k = m − 1 or j = m − 1, and none of these is free. The left and bottom triangles are always far.

*(b) Into 3-space.* Replace A_i = (0, 0, 1, a_i) by (ε, 0, 1, a_i) with a small ε > 0. All signs are strict, so all tetrahedra of K stay positive, and a fixed general vector still lies in exactly one cone. So the proof of Lemma 5 still applies. One ε serves for the finitely many choices. Now w > 0 on all corners of T. Divide by w: in the hyperplane w = 1, a copy of ℝ³, T becomes a set of tetrahedra that meet in common faces, and p becomes a point.

*(c) G is star-shaped around p.* T and p∗G have the same border G, so they cover every general point of this ℝ³ equally often, that is, 0 or 1 times. All tetrahedra of p∗G are positive (Lemma 3), so they have disjoint insides. Around p they fill every direction, because G is closed and all its triangles are positive as seen from p. So a general ray from p meets G once, and then every ray does, by the argument of Lemma 5. So T fills exactly the body inside G.

*(d) Closing.* By Lemma 6 there is one filling Z of the space between G and an octahedron that serves for all choices. Let p̄ be the vector of p with w = 1. The chain T + Z − (−p̄)∗O is closed, its tetrahedra are pairwise different and positive, and a general vector lies in exactly one of their cones. By the proof of Lemma 5, all tetrahedra of T ∪ Z meet in common faces. So T ∪ Z is a triangulation of its set X of corners, and X is the same for all choices. Different choices give different triangulations: by section 4 some edge B_jC_(k+1) belongs to one of the complexes T and not to the other, while G and Z do not change.

*(e) Count.* T, and so G, has at most (8/3)m + 2 corners. So |X| ≤ 73((8/3)m + 2) < 195m + 146. There are at least ((m − 3)² − 1)/3 free cells, so the exponent is at least (1/(3·195²) − o(1))|X|², and 1/(3·195²) > 8·10⁻⁶. For a given large n take the largest m with 195m + 146 ≤ n and put the missing points one after another inside a tetrahedron of Z, cutting it into four. No division by n! is needed, since the points are the same. ∎

**Remarks.** (1) All tetrahedra have volume, and the octahedron is strictly convex, so X can be moved into general position. (2) Chazelle and Shouraboura (1994) fill the space between a convex and a star-shaped polyhedron with order n log n tetrahedra. We read only the abstract. (3) The constant is not optimised.

## 6. Theorem 3: what cuts can see

Let K be a triangulated 3-sphere. For a set W of its corners let K[W] be all simplices of K with corners in W, and χ its Euler number (corners minus edges plus triangles minus tetrahedra). Give every corner x a vector x̂ in ℝ^r, any r of them linearly independent. The *cuts* are the splits of the corners into {w·x̂ > 0} and {w·x̂ < 0}, for w with no zero.

If K is the surface of a convex shape in ℝ⁴ and x̂ = (1, x) in ℝ⁵, then the cuts are the cuts by all hyperplanes, and whenever both parts of a cut are non-empty, each of them has χ = 1. (The piece of the surface on one side of the hyperplane is a ball, and it can be shrunk onto K[W]. K[W] itself need not be a ball, it can be a single edge.) For r = 4 one looks only at hyperplanes through one common point.

**Theorem 3.** Suppose χ(K[W]) = 1 for both parts of every cut in which both parts are non-empty.

- *(r = 4)* If the vectors lie in no closed half-space, the cones over the simplices of K form a complete simplicial fan. So K is a straight sphere.
- *(r = 5)* If the vectors lie in an open half-space, so that they are points of ℝ⁴, then K is the border of the convex hull of these points.

*Tag: TWO READERS (B342, B426). EXACT tests on 1,400 random systems on cyclic shapes with 6 and 7 corners.*

So "all cuts" is the same as convex, and "all cuts through one point" is only the same as straight.

**Proof.** For a non-empty simplex s let s also denote the closed cone over its vectors, and s\* = {w : w·x ≥ 0 on s}. Let 1_C be the function that is 1 on C and 0 elsewhere. For z in ℝ^r let c(z) be the number of simplices of K, the empty one included with the cone {0}, whose relatively open cone contains z.

Write the function of an open simplicial cone as the alternating sum over its closed faces, and collect. The coefficient of 1_s is the sum of (−1)^(dim s′ − dim s) over all simplices s′ that contain s, which is 1 − χ(link of s). The link of s is a sphere of dimension 2 − dim s, and for the empty simplex it is K itself with χ = 0. So

c = 1_({0}) − h, where h = Σ over non-empty s of (−1)^(dim s) 1_s.

There is a linear map D on sums of functions 1_C of closed convex cones with D(1_C) = 1_(C\*) (a standard fact, Lawrence). Let g = D(h), that is

g(w) = Σ over non-empty s of (−1)^(dim s) 1_(s\*)(w) = χ(K[{x : w·x̂ ≥ 0}]).

Let w ≠ 0. At most r − 1 corners have w·x̂ = 0, and their vectors are independent. So a small change of w makes these products positive and changes no other sign. Hence g(w) = 1 if the set {w·x̂ ≥ 0} is neither empty nor everything, and g(w) = 0 if it is empty or everything (because χ(K) = 0). Also g(0) = 0. D applied twice gives the identity, so h = D(g).

*No closed half-space.* Then g = 1 − 1_({0}), so h = D(g) = 1_({0}) − 1 and c = 1 everywhere. Every vector lies in exactly one relatively open cone. This is a complete simplicial fan.

*Open half-space.* Let P be the cone of all corners. It has full dimension. Then g = 1 − 1_(P\*) − 1_(int(−P\*)). We use D(1_(int Q)) = (−1)^r 1_(int(−Q\*)) for a pointed cone Q of full dimension. So h = 1_({0}) − 1_P − (−1)^r 1_(int P) and c = 1_P + (−1)^r 1_(int P). For r = 5 this is 1 on the border of P and 0 elsewhere. A cone of K inside the border of P lies in one facet of P. By general position a facet contains only 4 corners, so it is itself a cone of K. So K is the border of P. ∎

## 7. What Lean covers

Theorem 1 is proved in Lean 4 (version 4.37.1, with Mathlib v4.37.1), in the files `StraightSph`. No `sorry`, no added axiom, no `native_decide`. Lean uses only its three standard axioms (propext, Classical.choice, Quot.sound).

**The definition in Lean.** A straight sphere is a finite set of 4-element sets of vectors of ℝ⁴ such that each of these sets is linearly independent, every vector of ℝ⁴ lies in the cone over one of them, and the cones over any two of them meet exactly in the cone over their common elements.

**The statements in Lean, in words.**

1. (`manySpheres` in `Many.lean`) For every ε > 0 and all large n there are at least 2^((3/64 − ε)n²) straight spheres with exactly n corners, no two equal up to a change of names.
2. (`oneSet`) For every ε > 0 and all large n there are n different vectors in ℝ⁴ and at least 2^((3/64 − ε)n²) complexes on the names 0, …, n − 1, such that every one of them, with its corners at these same vectors, is a straight sphere that uses all n corners, and no two are equal up to a change of names.
3. (`oneSetFillings`) The same for the sets of tetrahedra: one set X of n vectors, none zero, no two on one ray, and at least 2^((3/64 − ε)n²) different straight spheres whose set of corners is exactly X.

There are no hypotheses beyond those named. Two steps are done in another way than above: Lemma 4 uses an explicit vector, and Lemma 5 uses signed sums over all tetrahedra instead of the degree of a map. The free cells are counted a little lower, with the same limit 3/64.

**On paper only.**

- That a complete simplicial fan, cut with a small sphere, is a triangulated 3-sphere (standard).
- The upper bounds quoted from the literature, so also the sentence that n² is the right order of the exponent.
- That the corners may be moved into general position, and that straight spheres need not come from convex shapes.
- **Theorem 2 and Lemma 6, and Theorem 3.** None of them is a statement in Lean.
- No human has read the Lean definitions.

## 8. What is quoted

| what | used for | read by us |
|---|---|---|
| I. Pak, *Quadratically many almost disjoint triangles in three dimensions*, hexagon:2612.06757 (2026) | the points A, B, C | web page and abstract, coordinates taken from there |
| E. Nevo, F. Santos, S. Wilson, *Many triangulated odd-dimensional spheres*, Math. Ann. 364 (2016), 737–762, doi 10.1007/s00208-015-1232-x (arXiv 1408.3501) | method of stripes and free local choices, division by n!; comparison (Theorem 1.5, Lemma 1.6, Corollary 4.11) | relevant parts of arXiv version 1; journal version not compared |
| T. K. Dey, *On counting triangulations in d dimensions*, Comput. Geom. 3 (1993), 315–325 | upper bound (comparison only) | abstract |
| J. A. De Loera, J. Rambau, F. Santos, *Triangulations*, Springer 2010, section 8.4 | a triangulation in 3-space is fixed by its edges (comparison only) | pages 397 and 398 only |
| J. Lawrence, the linear map 1_C → 1_(C\*) for cones | Theorem 3 | standard fact |
| B. Chazelle, N. Shouraboura, *Bounds on the size of tetrahedralizations*, SoCG 1994, doi 10.1145/177424.177975 | a forerunner of Lemma 6, not used | abstract |

## 9. Credit

- **I. Pak:** the coordinates of A, B, C. Without them none of this would exist.
- **E. Nevo, F. Santos, S. Wilson:** cutting a board of tetrahedra into stripes and joining each stripe to one corner, free local choices, the division by n!, the count of straight spheres with exponent n^(3/2), and the point sets with exponent n^(3/2).
- **T. K. Dey; J. A. De Loera, J. Rambau, F. Santos; G. Kalai; J. Pfeifle and G. M. Ziegler:** the upper bounds, the question on page 398 of the book, and the earlier counts of 3-spheres (G. Kalai, *Many triangulated spheres*, Discrete Comput. Geom. 3 (1988), 1–14; J. Pfeifle, G. M. Ziegler, *Many triangulated 3-spheres*, Math. Ann. 330 (2004), 829–837).
- **F. Bihan** (arXiv 2610.29808 and 2611.34336): the question about the degree that this collection of notes is about.

What this text contains besides these sources (we found no earlier source, see section 10): from Pak's points the stripes can be joined to the A-corners with flat tetrahedra; what is left closes with one more corner; the choices can be made freely without leaving the class of straight spheres; and the statement of section 5.

## 10. Literature

- **Theorems 1 and 2: we found no earlier source**, and nothing that implies them. Searched in December 2026: arXiv and alphaXiv, OpenAlex (lists of works citing Nevo-Santos-Wilson, Dey, Kalai, Pfeifle-Ziegler, by title), part of the Hexagon lists of December 2026, the web, and zbMATH Open through its public interface (some answers were cut off). For the step "one more corner closes the fan" there is a source: Fujino and Sato, arXiv 2612.36123 (22 December 2026), Theorem 1.3, make complete simplicial fans in ℝ⁴ from tetrahedra that fill a convex shape in 3-space, with one more ray (theorem and start of the proof read; no counts there).
- **Not searched: MathSciNet, Google Scholar, X.** Not opened: most of the book of De Loera, Rambau and Santos (chapter 6, page 396), the full texts of Dey 1993 and Dey-Shah 1997. A person with access to a library should look at section 6.1 and pages 390 to 400 of the book.
- **Theorem 3:** no literature search has been made for this statement. It is probably known (tight embeddings).

"Not found" does not mean that a statement was not known before.

## 11. What is not claimed

- No change of the bounds for Bihan's constant.
- Not that any of these spheres is, or is not, the surface of a convex shape.
- No comparison of the number of straight spheres with the number of all triangulated 3-spheres beyond the factor log n in section 4.
- The constants 3/64 and 8·10⁻⁶ are not claimed to be best possible.
- No claim that any statement here was unknown before.

## 12. Checks

All readers are Claude sessions; codes such as B340 are only their names. On December 26 this text was revised. B562 then read it as a whole.

| statement | readers | programs, all with whole numbers or fractions |
|---|---|---|
| Lemmas 1 to 5, Theorem 1 | B340, B341 derived every step again; B424, B425 read them again with their own programs. "One set of rays" was found by B341 | three separately written programs, m ≤ 13 with random choices, all choices for m = 6, 7, 8. B562, own program, whole numbers: all choices for m = 5 and 6, eight of the 32 for m = 7, one for m = 8, 10, 12, 16: all signs, no border, cover number 1 at random vectors; for m = 5, 6, 7 also: same corners and same surface G for all choices, different choices have different edges |
| Lean statements | B361, B362: same as on the page; `oneSet` is a little stronger | both compiled the files again; own whole-number tests |
| Theorem 2, Lemma 6 | B424, B425 derived every step again; their added reasons are worked in | author's program for m = 5, 6, 8, 10, 12, 16; B424: m = 5 to 8 with all 2, 8, 32, 256 choices and samples for m = 10, 13; B425: m = 5 to 12, and Lemma 6 on 1,578 random surfaces with 4 to 20 corners. Every inner triangle in exactly two tetrahedra on opposite sides, volumes add up |
| Theorem 3 | B342 (repairs worked in), B426 | 1,400 random systems |
| this write-up | B542, B560 | compared with the source pages; parts derived again; repairs worked in |

**Sizes for Theorem 2:**

| m | 5 | 6 | 8 | 10 | 12 | 16 |
|---|---|---|---|---|---|---|
| free cells | 1 | 3 | 8 | 16 | 27 | 56 |
| corners of T | 13 | 15 | 21 | 26 | 31 | 42 |
| points in all | 232 | 263 | 320 | 396 | 411 | 560 |
| tetrahedra of T | 26 | 38 | 73 | 117 | 172 | 315 |

The number of points in all depends on the order in which the program takes the corners; the table gives one run for each m. For m = 6 the runs gave between 230 and 263 points.

**Files.**
- `code/s1.py` (the corners and the stripes), `code/s4.py`, `code/s5.py` (Theorem 1: exact checks of the spheres), `code/close3.py` (Theorem 2; usage: `python3 close3.py m runs`), `code/cuts_test.py` (Theorem 3).
- Lean: [../lean-n4-all-shapes/](../lean-n4-all-shapes/README.md), folder `StraightSph/` (statements in `Statement.lean` and `Rays.lean`). Checksums of these files: `LEAN-FILES.sha256` (check with `sha256sum -c LEAN-FILES.sha256` in this folder).
- `SHA256SUMS`.
