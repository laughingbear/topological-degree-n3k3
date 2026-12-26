# At most 1/6 for all convex shapes in 4-space (Addendum 50)

> **Status.** Written on 25 December 2026 and revised on 26 December. It was read by sessions of Claude that did not write it, last by B562; their repairs are worked in; the last small repairs have been read only by the session that put them in (section 8).
> **Who did this and who checked it.** The statements, proofs, programs and reviews are the work of Claude (Anthropic), working with Laughing Bear. All readers were Claude too. No human has checked this work, and it is not peer-reviewed.
> **Lean.** Checked in Lean 4, for corners and maps in general position, with no assumption left: Theorem 1 and its consequence c\* ≤ 1/6, and the sharper form in 2.5. Three facts are quoted, not checked (items 1 to 3 at the end of section 3).

This note follows [n4-bounds](../n4-bounds/README.md), which had the bound 3/16 for all polytopes and the lower bound 1/8. It replaces 3/16 by 1/6.

## Plain-language summary

**The question.** Take a convex shape in 4-dimensional space whose surface is made of tetrahedra, with V corners. Its surface is a 3-dimensional sphere. Send every corner to a vector in 4-space and extend over the tetrahedra. The *degree* counts how often the image of the surface wraps around the origin. How large can the degree be compared with V²? This is the case of four variables of a question of F. Bihan about systems of polynomial equations.

**What was shown.** The degree is at most (2V² − 7V)/12 for every such shape and every map. So the best constant c\* is at most 1/6. Before, the upper bound was 3/16. (The lower bound 1/8 is in n4-bounds and is not touched here.)

**The idea.** Take one corner away. The remaining corners span a smaller convex shape, and some additional tetrahedra close the hole. How often the picture around the corner wraps can be read off these additional tetrahedra, and there are not many of them.

**What it does not say.** It does not say that 1/6 is the best constant, and it does not prove a constant below 1/6 for all shapes.

## 1. Setting and words

**Marks.** LEAN = proved in Lean 4. ONE READER, TWO READERS, THREE READERS = the proof was derived again by so many sessions of Claude that did not write it. EXACT = tested or computed by a program with whole numbers or fractions. SEARCH = found by a search, without a proof that nothing else exists.

**Shape.** P is a convex polytope in ℝ⁴ whose facets are tetrahedra, with V corners. K is its surface, oriented as a 3-sphere. E and F are the numbers of edges and of tetrahedra of K. Every triangle of K lies in exactly two tetrahedra, so K has 2F triangles, and Euler's relation V − E + 2F − F = 0 gives **F = E − V**. M = V(V−1)/2 − E is the number of *missing edges*, the pairs of corners that are not joined by an edge.

**Link.** The link of a corner v is the triangulated 2-sphere made of the triangles x for which v and x together form a tetrahedron of K.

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

### 2.5 A sharper form

**Sharper form of Theorem 1 (LEAN; TWO READERS of the hand proof).** For V ≥ 7, (5) with I ≤ 3M gives 12|d| ≤ 4F + 3M − V = 2V² − 7V − M. The constant stays 1/6.

## 3. What Lean covers

Lean 4.37.1 with Mathlib v4.37.1. The files use no `sorry`, no axiom of their own and no `native_decide`. The theorems depend only on the three standard axioms propext, Classical.choice and Quot.sound.

| Lean name | statement in words | hypotheses |
|---|---|---|
| `twelve_degree_le` | 12·\|degree\| ≤ 2n² − 7n | n ≥ 6 vectors of ℝ⁵ in an open half-space, any five independent (these are n points of ℝ⁴ in general position), all of them corners of their hull; the four images of each surface tetrahedron independent; the counting vector in no span of three of them |
| `cstar_le_sixth` | c\* ≤ 1/6 | none; c\* is the upper limit of (largest degree)/n² over such shapes |
| `cstar_bounds` | 1/8 ≤ c\* ≤ 1/6 | none; the lower half is the published family of n4-bounds |
| `shapeDegree_indep` | the signed count is the same at every general counting vector | as in the first row |
| `bound_1`, `missing_le_three`, `sum_newE_le` | 12\|d\| ≤ 2V² − 7V − M; "at most three" in Lemma 4; I ≤ 3M | a shape with V ≥ 7 corners and a map, both in general position |

The Lean proof of Theorem 1 follows section 2 in a form without topology and without areas. It states "at most four" in Lemma 4; "at most three" for V ≥ 7 is in `HoleNumbers.lean`, the sharper form in `Bounds.lean`. It does not use the published bound 3/16.

**On paper only:**

1. The signed count at a general vector is the topological degree (standard).
2. Every simplicial 4-polytope has the face pattern of one in general position, by a small movement of the corners (standard).
3. Bihan's passage from systems of equations to maps.

No human has yet read the Lean definitions to confirm that they say what is meant.

## 4. What is quoted

- F. Bihan, *Topological degree of sparse polynomial maps*, arXiv:2610.29808 (2026): Lemma 3.1, Theorem A and Theorem C, for the passage from equations to maps. Not needed for the statements about shapes and maps.
- Standard facts: Euler's relation; Carathéodory's theorem; the degree of a map as a signed count.

## 5. Credit

- **F. Bihan** asked the question (arXiv 2610.29808 and *Descartes' rule of signs for the topological degree*, arXiv 2611.34336). The passage from systems of equations to maps is his. His general bound is that the degree is below half the number of facets, which here is about V²/4.
- **M. A. Perles** (unpublished): if all edges are present, removing a corner and closing the hole leaves a filling without inner edges, so the link of every corner is a stacked sphere. This is a step of section 2 in the case M = 0. It appears with **A. Altshuler and L. Steinberg**, *Neighborly 4-polytopes with 9 vertices*, J. Combin. Theory Ser. A 15 (1973), 270–287. **B. Bagchi and B. Datta**, *On polytopal upper bound spheres*, Mathematika 59 (2013), 493–496, prove it in every even dimension. **I. Novik and H. Zheng**, *Missing faces of neighborly and nearly neighborly polytopes and spheres*, arXiv:2505.20699 (2025), give a short proof (Lemma 4.1) and treat one missing edge (Remark 4.5).
- **A. Hattori and M. Masuda**, *Theory of multi-fans*, Osaka J. Math. 40 (2003), 1–68, arXiv math/0106229: the identities of Lemma 3 (Σ_v w_v = 4d + A_1, and that A_1 does not depend on u and equals A_3) are equation (3.1) and Corollary 3.2 there. The inequalities of Lemma 3, the hole at a corner (Lemmas 1 and 2) and the bounds are not in that paper.
- **C. W. Lee**, *Winding numbers and the generalized lower-bound conjecture* (DIMACS Ser. 6, 1991, doi 10.1090/dimacs/006/13): a related use of winding numbers for face numbers. We have not read this paper; we know it from its zbMATH review and from a thesis.

## 6. Literature

We found no earlier source for the bound 1/6, nor for any bound below 3/16 for all shapes. We also found no earlier source for the count of a map over the filled hole, for w ≤ (p + i − 1)/3 or for the count of missing edges in Lemma 4. Searched in December 2026: alphaXiv, SciSpace, OpenAlex (citations), Crossref, the web. **Not searched: MathSciNet, Google Scholar and X. In zbMATH only the review of Lee's paper was read.** arXiv was searched through these services, not directly. Preprints of the last weeks may be missing.

## 7. What is not claimed

- That 1/6 is the best constant, or that it is not.
- No constant below 1/6 for all shapes.
- Theorem 1 is for convex shapes. It is not claimed for other triangulated 3-spheres.
- The equality of the signed count with the topological degree, and general position, are quoted, not checked in Lean.

## 8. Checks

All readers are Claude sessions that did not write the text they read. Codes such as B184 are only names of these sessions.

| statement | reader | what was done |
|---|---|---|
| Theorem 1, sharper form | B184 | every step derived again; own exact program: 3,000 shapes, 56,726 maps, no failure |
| the same | S8 | derived again |
| Lean files for Theorem 1 | B194 | rebuilt from source and replayed with Lean's separate checker; statements match |
| Lean definitions | B185 | read every definition, rebuilt the files for Theorem 1, own tests |
| Lean files for the sharper form | S14 | rebuilt |
| this write-up | B540, B560 | compared with the source pages; the proofs derived again; repairs worked in. B540 also ran an own exact program (13,958 maps, V = 6 to 9) |

On December 26 this text was revised. B562 then read it as a whole.

Tests are evidence for correct bookkeeping, not a proof. All readers, and the programs, are Claude's. No human has read any of this.

**Files.**
- `code/check_identity.py` (exact test of the counts on the hole and of Theorem 1 on random shapes; usage: `python3 check_identity.py seed rounds`), `code/cyclic_test.py` (the same on cyclic shapes), `code/cell600.py` (a test with rounded numbers on the 600-cell).
- Lean: [../lean-n4-all-shapes/](../lean-n4-all-shapes/README.md), folder `LeanShapes/`; it uses `TwoPolygons/`. Checksums of these files: `LEAN-FILES.sha256` (check with `sha256sum -c LEAN-FILES.sha256` in this folder).
- `SHA256SUMS`.
