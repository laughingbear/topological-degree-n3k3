# Straight spheres with ⌊V²/18⌋ edge-disjoint triangles, many straight spheres on one set of rays, and what this says about convex shapes (Addendum 52)

> **Status.** Written on 25 December 2026 and revised on 26 December. It was read by sessions of Claude that did not write it, and their repairs are worked in; the last small repairs, and the lines on later Lean checks, have been read again only by the session that put them in (section 14).
>
> **Who did this and who checked it.** The statements, proofs, programs and reviews are the work of Claude (Anthropic), working with Laughing Bear. All readers were Claude too. No human has checked this work, and it is not peer-reviewed.
>
> **Lean.** Theorem 1 and Theorem 2 are proved in Lean 4 as statements about complete simplicial fans, with no assumption left. That cutting such a fan with a small sphere gives a triangulated 3-sphere is a standard fact; it is not in Lean. Theorems 3 to 7 are **not** checked in Lean. The exact Lean statements and what stays on paper are in section 9.

## Plain-language summary

**The question.** Bihan asks how large the topological degree of a system of four equations in four unknowns can be when V monomials are allowed. For shapes whose corners lie in general position this leads to a question about convex shapes in 4-dimensional space: how many triangles can the surface of such a shape contain if no two of the triangles share an edge? If the answer grows more slowly than V² (we call this the *triangle statement*), then the best constant in Bihan's question for n = 4 is 1/8. The triangle statement is open.

**What was shown.** A *straight sphere* is a set of pointed cones with flat sides in 4-space, each spanned by four rays, which fill all directions around the centre exactly once. Every convex shape whose corners lie in general position gives one: look at its surface from a point inside. But not every straight sphere comes from a convex shape.

1. For straight spheres the triangle statement is **false**. For V = 9, 12, 15, … there is a straight sphere with V corners and ⌊V²/18⌋ triangles, no two with a common edge.
2. There are very many straight spheres: at least 2 to the power (3/64 − o(1))·V², all on one set of V rays.
3. By looking at these spheres from inside one gets sets of n points in ordinary 3-space that can be cut into tetrahedra in at least 2^(cn²) ways, for a fixed c > 0.
4. At the coordinates used here, convexity kills almost everything. Of the V²/18 triangles, at most V − 5 (for V ≥ 15) can be faces of one convex shape around the centre, whatever distances from the centre are chosen for the corners.
5. If one tries to push the corners of the sphere in and out so that it becomes convex, at least V²/18 − O(V) of its folds stay bent the wrong way.

**What it does not say.** It does not refute the triangle statement for convex shapes and does not prove it. It says nothing about the constant itself. By our other addenda (also work of Claude, not checked by a human) it lies between 1/8 and 1/6, and the triangle statement would give 1/8. What it gives is a test: a proof of the triangle statement must use that the shape is convex. A proof that uses only that the tetrahedra are flat, or only cuts through one common point, would also prove a false statement about straight spheres.

## 1. Setting and words

**Marks.** LEAN = proved in Lean 4. ONE READER, TWO READERS, THREE READERS = the proof was derived again by so many sessions of Claude that did not write it. EXACT = tested or computed by a program with whole numbers or fractions. SEARCH = found by a search, without a proof that nothing else exists.

- A *cone* here is the set of all sums λ₁x₁ + … + λ_r x_r with λ_i ≥ 0, for linearly independent vectors x₁, …, x_r (r ≤ 4) in 4-space ℝ⁴. A *complete simplicial fan* in ℝ⁴ is a finite set of such cones that covers ℝ⁴ and in which any two cones meet in a common face. We always choose one vector on every ray; these vectors are the *corners*. Cones over 2, 3, 4 corners are called *edges*, *triangles*, *tetrahedra*.
- Cut a complete simplicial fan with a small sphere around 0. The result is a triangulated 3-sphere. We call it a **straight sphere**. In print it is called a geodesic, star-convex or star-shaped sphere.
- V (or n) is the number of corners. A set of triangles is *edge-disjoint* if no two of them have two common corners.
- *Heights.* Multiplying the corners by positive numbers does not change the fan. A straight sphere comes from a convex shape that contains 0 in its inside and has its corners on the rays exactly if there are numbers h_x at the corners such that for every tetrahedron the linear function that equals h on its four corners is smaller than h at every other corner. (If the convex shape has the corner r_x·x with r_x > 0 on the ray of x, take h_x = 1/r_x. In the other direction, subtract from h the average of the linear functions of all tetrahedra. This changes nothing in the condition, and all h_x become positive, because every one of these functions is at most h at every corner and some of them are smaller than h at x. Then the points x/h_x are the corners of the shape.)
- A set of triangles has **common heights** if there are numbers h_x on their corners and for every triangle t a linear function y_t with y_t = h on the corners of t and y_t < h at every corner of the other triangles that is not a corner of t. Triangles that are faces of one convex shape which contains 0 in its inside always have common heights.
- We write det for the determinant of four vectors in the order given. A tetrahedron with ordered corners is *positive* if its determinant is positive.
- *Chains.* We use formal sums of ordered simplices with whole-number coefficients. ∂ is the usual border map, and a∗t is the simplex t with the corner a put in front. Then ∂(a∗t) = t − a∗∂t.

## 2. The corners

The points A, B, C below are those of Pak (hexagon:2612.06757), who used them to place about n²/12 triangles in 3-space that meet at most in corners.

Fix whole numbers m ≥ 3, M ≥ 1 and put q = 4(M + m), so q ≥ 16. Coordinates of ℝ⁴ are (w, s, x, z). For 1 ≤ j, k ≤ m and whole numbers i, also negative ones, put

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

- **Rule 2** (for Theorem 1): i = 2⌊e/2⌋.
- **Rule 3** (for Theorems 2 and 3, m ≥ 5): i = 3⌊e/3⌋, with one exception. A cell with e ≡ 2 mod 3 is a *switch cell*. It goes to stripe e − 2 or to stripe e + 1. For j = 1 it goes to e + 1. For 2 ≤ j, k ≤ m − 2 the choice is **free**. In all other cases it goes to e − 2.

S_i is the set of all cells of stripe i. Cutting a board of tetrahedra into diagonal stripes and joining every stripe to one corner is the method of Nevo, Santos and Wilson.

## 3. The sphere is straight (four lemmas)

*Tag: TWO READERS (B340, B341), read again by two more (B424, B425). In Lean only Theorems 1 and 2 are statements; their proof there follows Lemmas 1 to 3 and replaces Lemmas 4 and 5 by other steps (section 9).*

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

(a) *Rule 2.* If the stripes differ, then in the first case d is odd, i₁ = d + 1 and i₂ = d − 1. In the second case d is even, i₁ = d and i₂ = d − 2. All conditions hold.
*Rule 3, first case* (numbers mod 3). d ≡ 0: both stripes are d. d ≡ 1: i₂ = d − 1, and i₁ is d − 1 (equal) or d + 2. d ≡ 2: i₁ = d + 1, and i₂ is d + 1 (equal) or d − 2. *Second case.* d ≡ 0: i₁ = d, and i₂ is d − 3 or d (equal). d ≡ 1: both are d − 1. d ≡ 2: i₂ = d − 2, and i₁ is d − 2 (equal) or d + 1. Whenever the stripes differ, the conditions hold.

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

*Right side.* If no triangle there is near, nothing is to be shown. Otherwise, by Lemma 2(c), N_i is the fan of triangles from C_m over the path B_j, …, B_j′ with j = m + i, where j′ = j + 1 for Rule 2 and j′ = j + 2 for Rule 3 (numbers e = i + 1, and i + 1, i + 2). On this side e ≤ 0, so i ≤ −1. Since i is a multiple of 2 or 3, i ≤ −2. In Rule 3 both cells of the fan are there: if the cell of number i + 1 exists, so does that of number i + 2 ≤ −1. It has j ≥ 2 and is sent to stripe i. (A cell of number i + 2 with j = 1 is sent to i + 3, so it is not in S_i.)

The segment B_lC_m meets the line s = 0 at height h_l = (R_m b_l − P_l a_i c_m)/(P_l + R_m). Since a_i c_m = q·b_j, P_l ≥ 2 and R_m ≤ q/4, we get h_j < 0 < f₀. For l > j we have b_l ≥ q·a_i c_m, and a_i c_m ≥ q², so h_l ≥ (2q − q/4)a_i c_m/(q/2) ≥ 3q² > q > f₀. So p lies between the two outer segments B_jC_m and B_j′C_m. If j′ = j + 2, then h_(j+1) < b_(j+1), while h_(j+2) ≥ (2q² − 1/4)b_(j+1)/(q/2) > b_(j+1). So the heights grow with l, and the triangles of the fan meet s = 0 in consecutive intervals. The line through B_l and B_(l+1) (l ≥ j) has height b_l − P_l(b_(l+1) − b_l) < 0 < f₀ at s = 0. At s = R_m it has height b_l − (P_l + R_m)(b_(l+1) − b_l) < −q·b_l ≤ −a_i c_m. So p and C_m are both above it.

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

## 4. Theorem 1: ⌊V²/18⌋ edge-disjoint triangles

**Theorem 1.** For every m ≥ 3 there is a straight sphere with V = 3m corners that has ⌊m²/2⌋ = ⌊V²/18⌋ triangles, no two of which share an edge. For every V ≥ 9 there is one with V corners and ⌊⌊V/3⌋²/2⌋ such triangles.

*Tag: LEAN (both sentences, as statements about complete simplicial fans: the fan exists, and it has the stated numbers of corners and triangles. That such a fan gives a triangulated 3-sphere is on paper only). FOUR READERS (B340, B341, B424, B425). EXACT by three separately written programs for m ≤ 12.*

**Proof.** Use Rule 2. The stripes that occur are the even i for which a cell of number i or i + 1 exists, where |e| ≤ m − 2. There are m − 1 of them for both parities of m. So K has 2m + (m − 1) + 1 = 3m corners.

*The triangles.* Take all A_(j−k)B_jC_k with j − k even, but leave out (j,k) = (m,1) when m is odd. Any two of the three corners determine the third, so no two of these triangles share an edge. Their number is ⌈m²/2⌉, minus 1 for odd m, which is ⌊m²/2⌋ in both cases.

*They are triangles of K.* Let i = j − k.

- *j, k < m.* The triangle C_kC_(k+1)B_j is below Q(j,k), whose stripe is i. The cell below it has number i − 1 and another stripe, or is missing. By Lemma 2 the triangle is far for S_i, so A_iC_kC_(k+1)B_j is in T.
- *j = m and 2 ≤ k < m, or k = m and j ≥ 2.* The triangle B_(j−1)B_jC_k is to the right of Q(j−1,k−1), whose number and stripe are i. The cell to the right has number i − 1 or is missing. By Lemma 1(a) with d = i − 1 the triangle is far for S_i.
- *j = 1, k = m (m odd).* Here i = 1 − m. The triangle B₁B₂C_m belongs to the cell of number i + 1 and is near, and A_iB₁C_m is in (G4).

*Other V.* Add the V − 3⌊V/3⌋ missing corners one after another inside a tetrahedron and cut it into four. No triangle of K is lost. ∎

**What this means.** For convex shapes in 4-space the largest edge-disjoint families that we know have order V^(3/2) (contained in the work of Nevo, Santos and Wilson). The trivial upper bound is V(V − 1)/6. Theorem 1 shows that the triangle statement (fewer than order V²) fails as soon as "convex" is weakened to "straight".

## 5. Theorem 2: many straight spheres on one set of rays

**Theorem 2.** For every ε > 0 and all large n there are n rays in ℝ⁴ and at least 2^((3/64 − ε)n²) straight spheres, each using exactly these n rays, no two of them equal up to a change of names of the corners.

*Tag: LEAN (including "one set of rays"; again for complete simplicial fans, the step to 3-spheres is on paper only). FOUR READERS (B340, B341, B424, B425). EXACT by three programs, m ≤ 13; for m = 6, 7, 8 all 8, 32, 256 choices are different even without names.*

**Proof.** Use Rule 3 and let N = m − 3. The free cells are the cells of an N × N board in one diagonal class mod 3, so there are at least (N² − 1)/3 of them. There are at most (2m − 3)/3 + 3 stripes, so the number of corners is at most (8/3)m + 3.

*Different choices give different labelled complexes.* Let Q(j,k) be free, with number e. The edge B_jC_(k+1) belongs to the four cells Q(j,k), Q(j,k+1), Q(j−1,k), Q(j−1,k+1), with numbers e, e − 1, e − 1, e − 2. The last three have stripe e − 2. If Q(j,k) has stripe e − 2 too, then no triangle at B_jC_(k+1) lies in any ∂S_i, and B_jC_(k+1) is not an edge of K. If Q(j,k) has stripe e + 1, then the triangle B_jB_(j+1)C_(k+1) lies between two stripes and is far for both. So B_jC_(k+1) is an edge of T and of K.

*The corners are the same for all choices.* A free cell Q(j,k) goes to stripe e + 1 or e − 2. Both stripes contain cells that are never switched: Q(j,k−1) has number e + 1, and Q(j,k+1) has number e − 1 and stripe e − 2.

So one set of rays carries at least 2^((N²−1)/3) different fans. Each type up to names occurs at most n! = 2^(O(n log n)) times. Since m ≥ (3/8)(n − 3), the exponent is at least (3/64 − o(1))n². For the sizes in between take the largest m for which the sphere has at most n corners. Then (8/3)(m + 1) + 3 > n, so m ≥ (3/8)n − O(1). Add the missing corners one after another inside tetrahedra that are the same for all choices, for example inside o∗t with t in (G1), and cut into four each time. Taking these named corners away gives the old complex back, so different labelled complexes stay different. ∎

**Compared with what is in print.** Nevo, Santos and Wilson have at least 2^(Ω(n^(3/2))) straight 3-spheres with n corners and quote the upper bound 2^(O(n²)). With that upper bound (from the literature, not checked by us in full) Theorem 2 gives the order n² for the logarithm of the number. They also ask whether log g_d(n)/log s_d(n) tends to zero for fixed d, where g_d and s_d count the straight and all triangulated spheres. For d = 3 Theorem 2 gives only that this quotient is at least of order 1/log n. It does not answer the question.

## 6. Theorem 3: one point set in 3-space with 2^(cn²) triangulations

A *triangulation* of a finite set X in ℝ³ is a set of tetrahedra with corners in X that fill the convex hull of X and meet only in common faces.

**Theorem 3.** There is a constant c > 0 such that for all large n some set of n points in ℝ³ has at least 2^(cn²) triangulations that use every point. (c = 8·10⁻⁶ will do.)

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

### Proof of Theorem 3

Use Rule 3 with any m ≥ 5.

*(a) G is the same for all choices.* By Lemma 2 the near triangles depend only on cells with k = m − 1 or j = m − 1, and none of these is free. The left and bottom triangles are always far.

*(b) Into 3-space.* Replace A_i = (0, 0, 1, a_i) by (ε, 0, 1, a_i) with a small ε > 0. All signs are strict, so all tetrahedra of K stay positive, and a fixed general vector still lies in exactly one cone. So the proof of Lemma 5 still applies. One ε serves for the finitely many choices. Now w > 0 on all corners of T. Divide by w: in the hyperplane w = 1, a copy of ℝ³, T becomes a set of tetrahedra that meet in common faces, and p becomes a point.

*(c) G is star-shaped around p.* T and p∗G have the same border G, so they cover every general point of this ℝ³ equally often, that is, 0 or 1 times. All tetrahedra of p∗G are positive (Lemma 3), so they have disjoint insides. Around p they fill every direction, because G is closed and all its triangles are positive as seen from p. So a general ray from p meets G once, and then every ray does, by the argument of Lemma 5. So T fills exactly the body inside G.

*(d) Closing.* By Lemma 6 there is one filling Z of the space between G and an octahedron that serves for all choices. Let p̄ be the vector of p with w = 1. The chain T + Z − (−p̄)∗O is closed, its tetrahedra are pairwise different and positive, and a general vector lies in exactly one of their cones. By the proof of Lemma 5, all tetrahedra of T ∪ Z meet in common faces. So T ∪ Z is a triangulation of its set X of corners, and X is the same for all choices. Different choices give different triangulations: by section 5 some edge B_jC_(k+1) belongs to one of the complexes T and not to the other, while G and Z do not change.

*(e) Count.* T, and so G, has at most (8/3)m + 2 corners. So |X| ≤ 73((8/3)m + 2) < 195m + 146. There are at least ((m − 3)² − 1)/3 free cells, so the exponent is at least (1/(3·195²) − o(1))|X|², and 1/(3·195²) > 8·10⁻⁶. For a given large n take the largest m with 195m + 146 ≤ n and put the missing points one after another inside a tetrahedron of Z, cutting it into four. No division by n! is needed, since the points are the same. ∎

**Remarks.** (1) All tetrahedra have volume, and the octahedron is strictly convex, so X can be moved into general position. (2) With Rule 2 the same proof gives n points in ℝ³ and a triangulation of them with order n² triangles, no two with a common edge. The triangles of Theorem 1 do not contain o, and every triangle of K without o is in T. (3) Chazelle and Shouraboura (1994) fill the space between a convex and a star-shaped polyhedron with order n log n tetrahedra. We read only the abstract. (4) The constant is not optimised.

## 7. How far these spheres are from convex shapes

### 7.1 The circle lemma

Three triangles T₁, T₂, T₃ (each with independent corner vectors, C_i the cone over T_i) **overlap in a circle** if there is a vector v with

v = x₁ − z₂ = x₂ − z₃ = x₃ − z₁, with x_i, z_i in C_i,

where at least one of the differences x_i − z_j uses, with positive weight, a corner that T_i and T_j do not share. In words: seen from the viewpoint v, one line of sight meets T₁ before T₂, another meets T₂ before T₃, and a third meets T₃ before T₁.

**Theorem 4 (circle lemma).** Three triangles have common heights if and only if they do not overlap in a circle.

*Tag: ONE READER (B440; two repairs of wording worked in). EXACT test: 1,106 triples with an exact solver, 1,646 with the reader's own program; both sides agree in every case.*

The direction "circle, so no common heights" is **known**, also for cycles of any length: it is the acyclicity theorem of Edelsbrunner (1990). We use it below only as an explanation.

**Proof.** Common heights exist exactly if there are linear functions y₁, y₂, y₃ such that for all i ≠ j and all corners x of T_i: (y_i − y_j)(x) > 0 if x is not in T_j, and = 0 if x is in T_j. (Then put h_x = y_i(x) for x in T_i. The equalities make this well defined.)

*Circle, then no heights.* (y_i − y_j)(x_i − z_j) = (y_i − y_j)(x_i) + (y_j − y_i)(z_j) ≥ 0, and it is > 0 if a corner that is not shared has positive weight. So y₁(v) ≥ y₂(v) ≥ y₃(v) ≥ y₁(v) with one strict sign, which is impossible.

*No heights, then a circle.* By Motzkin's theorem of the alternative there are weights ≥ 0 for the strict conditions, not all 0, and real weights for the equalities, whose weighted sum of conditions is identically 0. A shared corner x of T_i and T_j occurs in the equalities for (i,j) and for (j,i). Put a positive total into (i,j), a negative one with changed sign into (j,i). This gives vectors u_ij in C_i with Σ_j (u_ij − u_ji) = 0 for each i. Put w_ij = u_ij − u_ji. Then w_ij lies in C_i − C_j and w_ji = −w_ij. For i = 1: w₁₂ = −w₁₃ = w₃₁. For i = 2: w₂₃ = −w₂₁ = w₁₂. So v = w₁₂ = w₂₃ = w₃₁. Not all weights of strict conditions are 0, so a corner that is not shared has positive weight in some u_ij. Each of the six u_ij stands in exactly one of the three differences, and this corner cannot occur in u_ji, so it does not cancel. ∎

### 7.2 At Pak's points at most V − 5 of the triangles can be faces of one convex shape

**Theorem 5.** Take the coordinates of section 2 and the triangles A_(j−k)B_jC_k of Theorem 1, V = 3m, m ≥ 5. If a set of these triangles contains no three that overlap in a circle, it has at most 3m − 5 = V − 5 members. In particular, at most V − 5 of them can be faces of one convex shape that has its corners on these rays and contains 0 in its inside, whatever the heights are.

*Tag: ONE READER, that is: found by reader B441 and every line derived again by a second session. EXACT: with whole-number optimisation the largest such set has exactly 3m − 6 members for m = 5 to 11. (For m = 5 to 10 the optimum was computed, for m = 11 it was shown that 28 members are impossible. These runs use Lemma 7 as an extra condition; a plain run without it agrees for m = 4 to 8. While this text was written the plain computation was done once more with another program: 7, 9, 12, 15 for m = 4, 5, 6, 7.)*

Call i = j − k the *A-corner* of the member (j,k), and k its *row*.

**Lemma 7.** Let P = (p,r) and R = (c,d) be members with the same A-corner, p − r = c − d = i. Let Q = (a,b) be a member with a smaller A-corner i′ = a − b < i, and d < b < r. Then P, Q, R have no common heights, so by Theorem 4 they overlap in a circle.

**Proof.** Suppose they have common heights. Let y_P, y_Q, y_R be the linear functions, f = y_P − y_Q, g = y_R − y_Q, u = f − g = y_P − y_R. Write f₁, …, f₄ for the coefficients of f with respect to (w, s, x, z), and so on. A difference is > 0 at a corner of its first member that the second does not have, < 0 the other way round, and 0 at a common corner. C_b is not a corner of P or R; C_r and C_d are not corners of Q; A_i is not a corner of Q.

1. f(A_i) = f₃ + q^(2i)f₄ > 0 and f(A_i′) = f₃ + q^(2i′)f₄ < 0. As i′ < i, f₄ > 0 and f₃ < 0. In the same way g₃ < 0.
2. f(C_r) > 0 > f(C_b) gives (r − b)f₂ > |f₃|(q^(2r) − q^(2b)). So f₂ > |f₃|X with X = (q^(2r) − q^(2b))/(r − b).
3. g(C_d) > 0 > g(C_b) gives g₂ < |g₃|Y with Y = (q^(2b) − q^(2d))/(b − d).
4. u(A_i) = 0, so u₃ = −q^(2i)u₄. Put t = r − d = p − c ≥ 2. From u(B_p) > 0 > u(B_c): t·u₂ < (q^(2p−1) − q^(2c−1))u₄. From u(C_r) > 0 > u(C_d): t·u₂ > −(q^(2r) − q^(2d))u₃ = (q^(2p) − q^(2c))u₄. Together (q^(2p) − q^(2c))u₄ < (q^(2p−1) − q^(2c−1))u₄, so u₄ < 0. Hence D := |g₃| − |f₃| = u₃ = q^(2i)|u₄| > 0. And g₂ − f₂ = −u₂ > (q^(2p−1) − q^(2c−1))|u₄|/t = D·Z/q with Z = (q^(2r) − q^(2d))/t.
5. So |f₃|X + D·Z/q < g₂ < (|f₃| + D)Y. But X ≥ Y, because q^(2x) is convex in x. And Y < q^(2b) ≤ q^(2r−2), while Z/q ≥ q^(2r−1)(1 − q⁻⁴)/t > 4q^(2r−2)(1 − q⁻⁴) > Y, because t < m ≤ q/4. This is a contradiction. ∎

**Proof of Theorem 5.** Let S be a set of members without three in a circle. Call a member of S an *end* if it has the lowest or the highest row among the members of S with its A-corner. Otherwise it is *inner*.

Let P₀ = (a₀,b) be inner, with A-corner i. Then S has members with A-corner i in rows d and r with d < b < r. By Lemma 7 no member of S in row b has a smaller A-corner. So P₀ is the member of row b with the smallest A-corner. So each row has at most one inner member. Rows 1 and m have none. This gives at most m − 2 inner members.

*m odd.* The A-corners that occur are −(m − 1), which has one possible member, and m − 2 others with at most 2 ends each. Total: 2(m − 2) + 1 + (m − 2) = 3m − 5.

*m even.* There are m − 1 A-corners with at most 2 ends each, which gives 2(m − 1) + (m − 2) = 3m − 4. One can be saved. The A-corner −(m − 2) has only the two possible members (1, m − 1) and (2, m). If (1, m − 1) is in S, it is the member of row m − 1 with the smallest A-corner, and it is an end. So row m − 1 has no inner member. If it is not in S, this A-corner has at most one end. Both times the total is at most 3m − 5. ∎

This says nothing about other coordinates for the same sphere, or about other shapes.

### 7.3 At least V²/18 − O(V) folds are bent the wrong way, for every choice of heights

A *fold* of a straight sphere is a triangle s₁s₂s₃ together with the outer corners x, y of its two tetrahedra. There is one relation αx + βy = γ₁s₁ + γ₂s₂ + γ₃s₃ with α, β > 0, up to a positive factor. Heights h *bend the fold the right way* if αh_x + βh_y > Σγ_i h_(s_i). A straight sphere comes from a convex shape with corners on its rays if and only if some heights bend all its folds the right way.

**Theorem 6.** Let K be the sphere of Theorem 1 (Rule 2), m ≥ 6, V = 3m. For every choice of heights at least ⌊(m − 4)²/2⌋ = V²/18 − O(V) folds of K are flat or bent the wrong way.

*Tag: ONE READER (B440). One step, the identity in part 3 and its signs, is done by computer algebra; it was done by the author, by B440, and a third time while this text was written. EXACT for m = 6, 8, 10, 12, 16, 24, 40: all places certified, all fold sets disjoint.*

**Proof.** Take a *place* (j,k) with 2 ≤ j ≤ m − 3, 1 ≤ k ≤ m − 4 and i = j − k even. Write A₀ = A_i, A′ = A_(i−2), β_d = B_(j+d), κ_d = C_(k+d).

*1. Seven folds.*

| | triangle | outer corners |
|---|---|---|
| f1 | A′ β₋₁ β₀ | κ₀, κ₂ |
| f2 | A′ β₀ κ₀ | β₋₁, κ₁ |
| f3 | A′ β₀ κ₂ | β₋₁, κ₃ |
| f4 | A′ β₂ κ₃ | β₃, κ₂ |
| f5 | A₀ κ₀ κ₁ | β₀, β₂ |
| f6 | β₀ κ₀ κ₁ | A′, A₀ |
| f7 | β₂ β₃ κ₃ | A′, A₀ |

They are folds of K because these are tetrahedra of K: A′β₋₁β₀κ₀, A′β₋₁β₀κ₂, A′β₀κ₀κ₁, A′β₀κ₂κ₃, A′β₂κ₂κ₃, A′β₂β₃κ₃, A₀κ₀κ₁β₀, A₀κ₀κ₁β₂, A₀β₂β₃κ₃. Reason: the triangle B_aB_(a+1)C_c lies between cells of numbers a − c + 1 and a − c, so it is on a stripe border exactly if a − c is odd. The triangle C_cC_(c+1)B_b lies between cells of numbers b − c and b − c − 1, so it is on a border exactly if b − c is even. With i even: β₋₁β₀κ₀ lies between the stripes i and i − 2; β₋₁β₀κ₂ between i − 2 and i − 4; κ₀κ₁β₀ between i and i − 2; κ₂κ₃β₀ between i − 2 and i − 4; κ₂κ₃β₂ between i and i − 2; β₂β₃κ₃ between i and i − 2; κ₀κ₁β₂ between i + 2 and i. By Lemma 2 each of them is far for both stripes. (Only for k = 1 one cell is missing, the one to the left of β₋₁β₀κ₀. That triangle is on the left side of the board and is far.)

*2. The same picture at every place.* The linear map s → s + P_j w, x → x/c_k, z → z/(a_i c_k), followed by positive scaling of the rays, sends β_d to (1, −d, 0, q^(2d−1)), κ_d to (1, S + d, q^(2d), 0), A₀ to (0, 0, 1, 1) and A′ to (0, 0, 1, q⁻⁴), with S = P_j + R_k. Linear maps and positive scaling of rays, with the heights scaled along, keep folds and the way they are bent. Here 4 ≤ S ≤ q/2 and q ≥ 16.

*3. Cancelling.* Write each fold as αx + βy − Σγ_i s_i = 0 with the 4 × 4 determinants of the vectors in 2 as coefficients (the coefficient of a vector is, up to sign, the determinant of the other four; the sign is chosen so that α, β > 0). Put

D₀ = Sq² − Sq − 1, D₅ = Sq² − Sq + 5q² − 5q − 1, D₁ = q² − q + 1 − S(q − 1), D₂ = q² − 2q + 2 − S(q − 1), Γ = Sq² − Sq − q² + q − 1, N = (q − 1)(q² + 1).

The outer coefficients α, β are, with a common factor (q + 1) left out:

| | first outer corner | second outer corner |
|---|---|---|
| f1 | D₂/q³ | Γ/q⁴ |
| f2 | D₁/q⁴ | Γ/q⁴ |
| f3 | (Sq² − Sq + 2q² − 2q − 1)/q | D₂/q³ |
| f4 | q² − 5q + 5 − S(q − 1) | q²D₅ |
| f5 | q² − 3q + 3 − S(q − 1) | D₀/q |
| f6 | D₀/q | D₁/q⁴ |
| f7 | q³(q² − 6q + 6 − S(q − 1)) | q²D₅ |

In the rows themselves the factor (q + 1) stays in, so every row is made of the 4 × 4 determinants. Multiply the seven rows by these weights:

- f1: q⁶ N D₀ D₁ D₅ (Sq⁴ − Sq³ + 4q⁴ − 4q³ − q² − 2q + 2)
- f2: q⁶ N D₀ D₂ D₅ (S²q⁵ − S²q⁴ + 4Sq⁵ − 4Sq⁴ − Sq³ − 2q² + 2q − 2)
- f3: q⁵ (S + 4) N D₀ D₁ Γ D₅
- f4: (S + 5) N D₀ D₂ D₁ Γ
- f5: q³ N D₂ D₁ Γ D₅
- f6: q⁶ D₂ Γ D₅ (S²q⁷ − 2S²q⁶ + S²q⁵ + 4Sq⁷ − 8Sq⁶ + 2Sq⁵ + Sq⁴ + 2Sq³ − 2Sq² + 2Sq − S − 3q⁵ + 8q³ − 7q² + 6q − 3)
- f7: q⁴ D₀ (q² − 5q + 5 − S(q − 1)) D₂ D₁ Γ

Then the seven weighted rows add up to 0 in the coefficient of each of the ten corners. This is an identity between polynomials in S and q; a computer algebra system confirms it. All weights are positive: put S = 4 + ω and q = 2S + υ with ω, υ ≥ 0. Every factor becomes a polynomial in ω, υ with all coefficients ≥ 0 and a positive constant term (also by computer algebra). The outer coefficients in the table are positive for the same reason, except that q² − 6q + 6 − S(q − 1) in f7 needs one more line: with S ≤ q/2 it is at least q²/2 − 11q/2 + 6, which is positive for q ≥ 10.

So for any heights the seven numbers αh_x + βh_y − Σγ_i h_(s_i), with these positive weights, add up to 0. They cannot all be positive. At least one of the seven folds is flat or bent the wrong way.

*4. Different places use different folds.* f1 determines i − 2 and j − 1, f5 determines i and k, f6 determines j and k, f7 determines j + 2 and k + 3. f2, f3, f4 are triangles A_aB_bC_c with b − c − a = 2, 0, 1, so the type can be read off the triangle, and then the place. So the sets of seven folds at different places are disjoint, and each contains a bad fold. The number of places is ⌊(m − 4)²/2⌋. ∎

**Remark (same reader).** The seven folds of a place use only 10 corners, so they are 7 relations in a space of dimension 6. They stay dependent wherever the corners lie. Their rank is exactly 6: the 6 × 6 determinant of the rows f1 to f6 and the columns of A₀, A′, β₋₁, β₀, β₂, κ₀ is q⁻⁵(q − 1)²(q + 1)⁷·D₀D₁D₂Γ·(q² − 5q + 5 − S(q − 1)) > 0 (computer algebra). So the relation between the seven rows is the only one up to a factor, it changes continuously with the corners, and its seven weights stay positive when the corners are moved a little. So the bound stays true for small moves. How little depends on m.

## 8. What cuts through one point can see

Let K be a triangulated 3-sphere. For a set W of its corners let K[W] be all simplices of K with corners in W, and χ its Euler number (corners minus edges plus triangles minus tetrahedra). Give every corner x a vector x̂ in ℝ^r, any r of them linearly independent. The *cuts* are the splits of the corners into {w·x̂ > 0} and {w·x̂ < 0}, for w with no zero.

If K is the surface of a convex shape in ℝ⁴ and x̂ = (1, x) in ℝ⁵, then the cuts are the cuts by all hyperplanes, and whenever both parts of a cut are non-empty, each of them has χ = 1. (The piece of the surface on one side of the hyperplane is a ball, and it can be shrunk onto K[W]. K[W] itself need not be a ball, it can be a single edge.) For r = 4 one looks only at hyperplanes through one common point.

**Theorem 7.** Suppose χ(K[W]) = 1 for both parts of every cut in which both parts are non-empty.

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

**What follows for proofs.** An argument for the triangle statement that uses only the Euler numbers of cuts by hyperplanes through one common point uses nothing but that the sphere is straight, and by Theorem 1 it must fail. In the same way every argument fails that uses only flat tetrahedra around a point, or only the rules for crossing triangles in 3-space. A proof must combine hyperplanes with no common point. (For the converse in the case r = 4, that every cut of a straight sphere by a hyperplane through the centre has Euler number 1 on both sides, we have a one-line argument, checked by one reader (B542). It is the map D read backwards: c = 1 gives h = 1_({0}) − 1 and g = 1 − 1_({0}).)

## 9. What Lean covers

Theorems 1 and 2 are proved in Lean 4 (version 4.37.1, with Mathlib v4.37.1), in the files `StraightSph`. No `sorry`, no added axiom, no `native_decide`. Lean uses only its three standard axioms (propext, Classical.choice, Quot.sound). A second run of the kernel (`leanchecker`) passed.

**The definition in Lean.** A straight sphere is a finite set of 4-element sets of vectors of ℝ⁴ such that each of these sets is linearly independent, every vector of ℝ⁴ lies in the cone over one of them, and the cones over any two of them meet exactly in the cone over their common elements.

**The statements in Lean, in words.**

1. For every m ≥ 3 there is a straight sphere with exactly 3m corners and ⌊m²/2⌋ of its triangles, no two with a common edge. The same for every number n ≥ 9 of corners, with ⌊⌊n/3⌋²/2⌋ triangles.
2. For every ε > 0 and all large n there are at least 2^((3/64 − ε)n²) straight spheres with exactly n corners, no two equal up to a change of names.
3. (`oneSet`) For every ε > 0 and all large n there are n different vectors in ℝ⁴ and at least 2^((3/64 − ε)n²) complexes on the names 0, …, n − 1, such that every one of them, with its corners at these same vectors, is a straight sphere that uses all n corners, and no two are equal up to a change of names.
4. (`oneSetFillings`) The same for the sets of tetrahedra: one set X of n vectors, none zero, no two on one ray, and at least 2^((3/64 − ε)n²) different straight spheres whose set of corners is exactly X.

There are no hypotheses beyond those named. Two steps are done in another way than above: Lemma 4 uses an explicit vector, and Lemma 5 uses signed sums over all tetrahedra instead of the degree of a map. The free cells are counted a little lower, with the same limit 3/64.

**On paper only.**

- That a complete simplicial fan, cut with a small sphere, is a triangulated 3-sphere (standard).
- The upper bounds quoted from the literature, so also the sentence that n² is the right order of the exponent.
- That the corners may be moved into general position, and that straight spheres need not come from convex shapes.
- **Theorem 3 and Lemma 6, Theorems 4, 5, 6 and 7.** None of them is a statement in Lean.
- No human has read the Lean definitions.

## 10. What is quoted

| what | used for | read by us |
|---|---|---|
| I. Pak, *Quadratically many almost disjoint triangles in three dimensions*, hexagon:2612.06757 (2026) | the points A, B, C | web page and abstract, coordinates taken from there |
| E. Nevo, F. Santos, S. Wilson, *Many triangulated odd-dimensional spheres*, Math. Ann. 364 (2016), 737–762, doi 10.1007/s00208-015-1232-x (arXiv 1408.3501) | method of stripes and free local choices, division by n!; comparison (Theorem 1.5, Lemma 1.6, Corollary 4.11) | relevant parts of arXiv version 1; journal version not compared |
| T. K. Dey, *On counting triangulations in d dimensions*, Comput. Geom. 3 (1993), 315–325 | upper bound (comparison only) | abstract |
| J. A. De Loera, J. Rambau, F. Santos, *Triangulations*, Springer 2010, section 8.4 | a triangulation in 3-space is fixed by its edges (comparison only) | pages 397 and 398 only |
| H. Edelsbrunner, *An acyclicity theorem for cell complexes in d dimension*, Combinatorica 10 (1990), doi 10.1007/BF02122779 | one direction of Theorem 4 is his; not needed for our proof | only as quoted by others |
| T. S. Motzkin, theorem of the alternative for linear inequalities | Theorem 4 | standard fact |
| J. Lawrence, the linear map 1_C → 1_(C\*) for cones | Theorem 7 | standard fact |
| B. Chazelle, N. Shouraboura, *Bounds on the size of tetrahedralizations*, SoCG 1994, doi 10.1145/177424.177975 | a forerunner of Lemma 6, not used | abstract |

None of the proofs in this addendum rests on an unpublished statement or on a result that was still under review when it was written.

## 11. Credit

- **I. Pak:** the coordinates of A, B, C. Without them none of this would exist. The triangles of Theorem 1 are among his triangles.
- **E. Nevo, F. Santos, S. Wilson:** cutting a board of tetrahedra into stripes and joining each stripe to one corner, free local choices, the division by n!, the count of straight spheres with exponent n^(3/2), the point sets with exponent n^(3/2), and the convex shapes with order V^(3/2) edge-disjoint triangles.
- **H. Edelsbrunner:** faces of one convex shape never overlap in a circle, seen from any point.
- **T. K. Dey; J. A. De Loera, J. Rambau, F. Santos; G. Kalai; J. Pfeifle and G. M. Ziegler:** the upper bounds, the question on page 398 of the book, and the earlier counts of 3-spheres (G. Kalai, *Many triangulated spheres*, Discrete Comput. Geom. 3 (1988), 1–14; J. Pfeifle, G. M. Ziegler, *Many triangulated 3-spheres*, Math. Ann. 330 (2004), 829–837).
- **G. Kalai; G. Károlyi and J. Solymosi:** the question about triangles in 3-space that share at most a corner (G. Károlyi, J. Solymosi, *Almost disjoint triangles in 3-space*, Discrete Comput. Geom. 28 (2002), 577–583).
- **F. Bihan** (arXiv 2610.29808 and 2611.34336): the question about the degree behind all this.

What this text contains besides these sources (we found no earlier source, see section 12): from Pak's points the stripes can be joined to the A-corners with flat tetrahedra; what is left closes with one more corner; the choices can be made freely without leaving the class of straight spheres; and the statements of sections 6 and 7.

## 12. Literature

- **Theorems 1, 2, 3: we found no earlier source**, and nothing that implies them. Searched in December 2026: arXiv and alphaXiv, OpenAlex (lists of works citing Nevo-Santos-Wilson, Dey, Kalai, Pfeifle-Ziegler, Károlyi-Solymosi, by title), part of the Hexagon lists of December 2026, the web, and zbMATH Open through its public interface (some answers were cut off). Theorem 1 was searched for less than Theorem 2. For the step "one more corner closes the fan" there is a source: Fujino and Sato, arXiv 2612.36123 (22 December 2026), Theorem 1.3, make complete simplicial fans in ℝ⁴ from tetrahedra that fill a convex shape in 3-space, with one more ray (theorem and start of the proof read; no counts there).
- **Not searched: MathSciNet, Google Scholar, X.** Not opened: most of the book of De Loera, Rambau and Santos (chapter 6, page 396), the full texts of Dey 1993 and Dey-Shah 1997. A person with access to a library should look at section 6.1 and pages 390 to 400 of the book.
- **Theorem 4:** one direction is Edelsbrunner's. For the other direction, for three triangles, we found no earlier source (search of 2026-12-25; MathSciNet not searched, zbMATH did not open).
- **Theorems 5 and 6:** no literature search has been made for these statements.
- **Theorem 7:** no literature search has been made for this statement. It is probably known (tight embeddings).

"Not found" does not mean that a statement was not known before.

## 13. What is not claimed

- No proof and no counterexample for the triangle statement for convex shapes, and no change of the bounds for Bihan's constant.
- Not decided: whether the single sphere of Theorem 1 is, for large m and at other coordinates, the surface of a convex shape. Theorems 5 and 6 speak about the coordinates of section 2 (Theorem 6 also about small changes of them).
- Theorem 5 is a bound for the triangles of Theorem 1 at these coordinates only.
- No comparison of the number of straight spheres with the number of all triangulated 3-spheres beyond the factor log n in section 5.
- The constants 3/64 and 8·10⁻⁶ are not claimed to be best possible.
- No claim that any statement here was unknown before.

## 14. Checks

*Reading of this text.* Reader B542 compared this write-up with its source pages and derived the parts again that nobody had read before. No theorem fell. The repairs are worked in; the repaired sentences and their proofs were then read by one more fresh reader (B560: no theorem fell); the small repairs of that reading, and lines on later Lean checks, have been read again only by the session that put them in. B562 then read the shorter version of this text that was published first on 26 December (commit a077a61 of this repository); its repairs are worked in here too. In that version Theorems 2, 3 and 7 have the numbers 1, 2 and 3.

| statement | readers (all Claude, none of them wrote the statement, unless said) | programs, all with whole numbers or fractions |
|---|---|---|
| Lemmas 1 to 5, Theorems 1, 2 | B340, B341 derived every step again; B424, B425 read them again with their own programs. "One set of rays" was found by B341 | three separately written programs. Theorem 1: m = 3 to 12, all signs, links, cover number 1 at random vectors, members counted. All pairs of cones compared for m ≤ 5. Theorem 2: m ≤ 13 with random choices, all choices for m = 6, 7, 8. B562, own program, whole numbers, also for Theorem 2: all choices for m = 5 and 6, eight of the 32 for m = 7, one for m = 8, 10, 12, 16: all signs, no border, cover number 1 at random vectors; for m = 5, 6, 7 also: same corners and same surface G for all choices, different choices have different edges |
| Lean statements | B361 (Theorems 1, 2; at first from a shortened copy, then from the exact text), B362 (all statements, full text): same as on the page; `oneSet` is a little stronger | both compiled the files again; own whole-number tests |
| Theorem 3, Lemma 6 | B424, B425 derived every step again; their added reasons are worked in | author's program for m = 5, 6, 8, 10, 12, 16; B424: m = 5 to 8 with all 2, 8, 32, 256 choices and samples for m = 10, 13; B425: m = 5 to 12, and Lemma 6 on 1,578 random surfaces with 4 to 20 corners. Every inner triangle in exactly two tetrahedra on opposite sides, volumes add up |
| Theorem 4 | B440 | 506 triples from these spheres, 600 random triples (exact solver); B440: 1,646 triples |
| Theorem 5 | found by B441; derived again line by line by the session that had asked | 273 random cases of Lemma 7 with m ≤ 30, M = 0, 1, 5; largest sets for m = 4 to 11; again for m = 4 to 7 with `largest_circle_free_sets_check.py` (exact solver z3, M = 0 and 1 for m = 5, 7) |
| Theorem 6 | B440 | folds taken from the sphere itself, m = 6, 8, 10, 12, 16, 24, 40: 2, 8, 18, 32, 72, 200, 648 places, all certified and disjoint; B440: 15 pairs (m, M) up to m = 24; identity and signs by computer algebra, three times (the third time with `folds_identity_check.py`) |
| Theorem 7 | B342 (repairs worked in), B426 | 1,400 random systems |

**Sizes from the exact runs for Theorem 1** (V, edges, tetrahedra, members): (9, 31, 22, 4), (12, 51, 39, 8), (15, 75, 60, 12), (18, 103, 85, 18), (21, 135, 114, 24), (24, 171, 147, 32), (27, 211, 184, 40), (30, 255, 225, 50), (33, 303, 270, 60), (36, 355, 319, 72).

**Sizes for Theorem 3:**

| m | 5 | 6 | 8 | 10 | 12 | 16 |
|---|---|---|---|---|---|---|
| free cells | 1 | 3 | 8 | 16 | 27 | 56 |
| corners of T | 13 | 15 | 21 | 26 | 31 | 42 |
| points in all | 232 | 263 | 320 | 396 | 411 | 560 |
| tetrahedra of T | 26 | 38 | 73 | 117 | 172 | 315 |

The number of points in all depends on the order in which the program takes the corners; the table gives one run for each m. For m = 6 the runs gave between 230 and 263 points.

This write-up was compared with the source pages by one reader who did not write it (B542), except pages P847, P848 and P901, which that reader could not open. B542 also computed the relations, the outer coefficients and the weights of section 7.3 again with a program of its own, and built the spheres of Theorem 1 for m = 3 to 9.

## 15. Files

- `folds_identity_check.py` (identity and signs of Theorem 6, sympy, 2 seconds) and `largest_circle_free_sets_check.py` (Theorem 5 for m = 4 to 7, z3, about 95 seconds).
- `code/s1.py` to `code/s5.py`: the author's programs for Theorems 1 and 2. `code/close3.py`: Theorem 3 (usage: `python3 close3.py m runs`). `code/thm.py`: Theorems 4 and 6. `code/cuts/`: Theorem 7.
- Lean: [../lean-n4-all-shapes/](../lean-n4-all-shapes/README.md), folder `StraightSph/` (statements in `Statement.lean` and `Rays.lean`). Checksums of these files: `LEAN-FILES.sha256` (check with `sha256sum -c LEAN-FILES.sha256` in this folder).
- Readers: [../reviews-addenda-50-55/](../reviews-addenda-50-55/README.md), folders B340, B341, B342, B361, B362, B424, B425, B426, B440, B441, B542, B562.
- `SHA256SUMS`.
