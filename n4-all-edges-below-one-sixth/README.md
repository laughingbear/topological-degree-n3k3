# Below 1/6 when every two corners are joined by an edge (Addendum 51)

> **Since 2026-12-27:** the constant is 1/8 for all shapes, also when edges are missing: [../n4-one-eighth/](../n4-one-eighth/README.md) (checked in Lean; no human has checked it). That result has no rate; for a given V the bounds of this page are still our explicit ones when every two corners are joined.

> **Status.** Written on 25 December 2026 and revised on 26 December. It was read by sessions of Claude that did not write it, and their repairs are worked in; the last small repairs, and the lines on later Lean checks, have been read again only by the session that put them in (section 13).
>
> **Who did this and who checked it.** The statements, proofs, programs and reviews are the work of Claude (Anthropic), working with Laughing Bear. All readers were Claude too. No human has checked this work, and it is not peer-reviewed.
>
> **Lean.** Checked in Lean 4, for corners and maps in general position: **the main result, Theorem 51.1(a), the bound (1/6 − 3.11·10⁻⁵)V²**; the first step towards it, Theorem 51.1(b), with 1.54·10⁻⁵; and the earlier Theorem 51.4. No assumption is left in any of them. **Not** checked in Lean: Theorems 51.2 and 51.3.

**This addendum is about shapes with all edges present only.** If some pair of corners is not joined by an edge, the theorems here do not apply as they stand; missing edges are open in general (section 12.1). For all shapes the best bounds stay 1/8 ≤ c\* ≤ 1/6 ([n4-bounds](../n4-bounds/README.md) and [Addendum 50](../n4-one-sixth-all-shapes/README.md)).

## Plain-language summary

**The question.** Take a convex shape in 4-dimensional space whose surface is made of tetrahedra, with V corners. Send every corner to a point of a 3-dimensional sphere and extend over the tetrahedra. The *degree* d counts how often the image wraps around the sphere. How large can |d| be, compared with V²? This is Bihan's question about systems of four equations, in geometric form. Over all shapes the best constant lies between 1/8 and 1/6.

**What was shown.** Suppose that every two corners are joined by an edge.

1. The constant is below 1/6: **|d| ≤ (1/6 − 3.11·10⁻⁵)V² for V ≥ 7.** This is checked in Lean with no assumption left, for corners and maps in general position (section 8 says what stays on paper).
   The first step was the same bound with 1.54·10⁻⁵ in place of 3.11·10⁻⁵. It uses the same method with another set of data and is checked in Lean too.
2. Fewer than half of all edges lie in exactly three tetrahedra (for V ≥ 7): their number is at most V(V − 3)/4.
3. If the degree comes near V²/6, their number stays below V²/4 by a fixed share of V².

**The idea of the first result.** The bound 1/6 comes from an exact count. In that count certain sign rules have to hold everywhere if the degree is to reach V²/6. Every place where a rule is broken costs a fixed price. One then shows that around every edge, whatever the number of tetrahedra at it, some price is paid on average. Around one edge this is a finite check, done by computer.

**What it does not say.** It does not prove 1/8. It does not cover shapes in which some pairs of corners are not joined. **Missing edges are open** in general, so there is no constant below 1/6 for all shapes (section 12.1). The gains are small, and we have no reason to think they are the best possible.

## 1. Setting and words

**Marks.** LEAN = proved in Lean 4. ONE READER, TWO READERS, THREE READERS = the proof was derived again by so many sessions of Claude that did not write it. EXACT = tested or computed by a program with whole numbers or fractions. SEARCH = found by a search, without a proof that nothing else exists.

A **shape** is the convex hull of V points in ℝ⁴ in general position (no five on a hyperplane), all of them corners. Its surface K consists of tetrahedra. **In this whole text every two corners are joined by an edge.** Then every set of at least six of the corners, and also every five, again spans such a shape. The *surface tetrahedra* and *surface triangles* are those of K.

**Counts.** K is a 3-sphere, so its number of tetrahedra is F = E − V = V(V − 3)/2, where E = V(V − 1)/2 is the number of edges. The *degree* of an edge is the number of tetrahedra of K that contain it; it is at least 3. The other corners of these tetrahedra form the *ring* c₁, …, c_k of the edge, in circular order. E₃ is the number of edges of degree 3. If vu has degree 3 with ring x, y, z we write **vu | xyz** and call xyz its *link triangle*.

**Six corners.** Six points in general position in ℝ⁴ split in exactly one way into two groups whose convex hulls meet (Radon). Here the split is always 3 and 3: a split 1 and 5 would put a corner inside, and a split 2 and 4 would mean that two corners are not joined by an edge.

**The map.** Every corner c has a vector w_c in ℝ⁴; any four of them are independent. A surface tetrahedron t is *positive* or *negative* according to the sign of the determinant of its four vectors, taken in the orientation of K. Let q be the number of negative ones. For a direction u in general position write u as a combination of the four vectors of t. A_j(u) is the signed number of surface tetrahedra for which exactly j of the four coefficients are negative. The degree is d = A₀(u), for every u. General position can be reached by a small movement that changes neither K nor d.

**Holes.** For a corner v let N_v be the set of tetrahedra of the surface of the hull of the other corners that are not in K. They fill the hole that v leaves; we call them the *hole tetrahedra at v*, and (v, T) with T in N_v a *hole pair*. Equivalently, v is the only corner on its side of the hyperplane of T.

**Levels.** Let T be any four corners and take one side of its hyperplane. Let B be the set of all corners on that side; they lie *beyond* T. For v in B the pair (T, v) has *level* |B|. Level 1 means hole pair.

**Signs of five corners.** For S = v + T (five corners, a 4-simplex) let λ_i be the sign of the face of S opposite s_i, in the boundary of S. S is *even* or *odd* according to the number of positive λ_i. For a hole pair (v, T) let a be the number of positive λ_i with i in T, and z = 4 − a the number of negative faces of S that contain v. Put def = 2, 0, 1, 2, 0 for a = 0, 1, 2, 3, 4. A hole pair has *pattern (5)* if all five λ are positive, and *pattern (1)* if exactly one is positive and it belongs to a corner x of T. Let j be the number of the four faces of S containing v that are not in K. The triangles of T on such faces are the *inner* triangles, the others the *border* triangles.

## 2. Results

> **Theorem 51.1.** Let every two of the V ≥ 7 corners be joined by an edge. Then for every vertex map
> (a) (main result) |d| ≤ (1/6 − ε₂/840)V² with ε₂ = 523987/20000000, that is (1/6 − 3.11·10⁻⁵)V²;
> (b) (the first step) |d| ≤ (1/6 − ε₁/840)V² with ε₁ = 32347/2500000, that is (1/6 − 1.54·10⁻⁵)V².

*Tag.* (a) and (b): LEAN, for corners and map in general position, no assumption left. On paper: (a) ONE READER for the whole of it, with programs of its own; two further sets of programs, written for (b), agree. (b) TWO READERS (one for the hand part, one for the whole chain). Both are computer-assisted. (a) implies (b); (b) is kept because it was found and checked first, with a separate set of data. Proof: section 4. The indices 1 and 2 of ε and of the certificates follow the order in which they were found.

> **Theorem 51.2.** Let every two of the V ≥ 7 corners be joined by an edge. Then E₃ ≤ V(V − 3)/4.

*Tag.* ONE READER for each step. By hand, except for one of fifteen cases, which is a finite check of 2,981,160 pairs; that check was done by three separately written programs, the last one while this text was written ([code/check_R2.py](code/check_R2.py)). Proof: section 5.

> **Theorem 51.3.** Take shapes with every two corners joined by an edge, V → ∞, and maps with |d|/V² → 1/6. Then E₃ ≤ (1/4 − 1/3600 + o(1))V², and, with n_k the number of edges of degree k, 4n₅ + 2n₇ + n₈ ≥ (1/600 − o(1))V².

*Tag.* TWO READERS for the mathematics with the numbers 1/7200 and 1/1200; ONE READER for the better numbers printed here. Computer part (54 small cases): three separately written programs. By Theorem 51.1 no such family exists; the statement is kept because its proof is separate from that of 51.1 and shows what a map near 1/6 would have to look like. Proof: section 6.

> **Theorem 51.4 (the earlier form).** For V ≥ 6 and every two corners joined by an edge, |d| ≤ (1/6 − 1.4·10⁻¹⁴)V².

*Tag.* LEAN, for corners and map in general position (there with 1/6 − 4·10⁻¹²); THREE READERS on paper. For V ≥ 7 it is replaced by Theorem 51.1. Section 7 gives its idea.

## 3. Tools

### 3.1 The hole at a corner

**Lemma 1.** For V ≥ 6, N_v has V − 4 tetrahedra and V − 5 inner triangles. It is a ball without inner corners and inner edges, and its tetrahedra are glued along the inner triangles in the form of a tree. For every edge vu of degree k, the hole tetrahedra at v that contain u, seen as triangles T − u, triangulate the k-gon that is the ring of vu, without inner corners: k − 2 triangles, k border sides and k − 3 inner sides. This triangulation is the **fan at (v, u)**.

*Proof.* The ring of v is a 2-sphere on V − 1 corners, so K has 2V − 6 tetrahedra at v. The hull of the other corners has (V − 1)(V − 4)/2 surface tetrahedra. So |N_v| = (V − 1)(V − 4)/2 − (V(V − 3)/2 − (2V − 6)) = V − 4. N_v is the part of that surface which is seen from v, a ball, and its border is the ring sphere of v with 2V − 6 triangles. So there are (4(V − 4) − (2V − 6))/2 = V − 5 inner triangles, and a connected complex of V − 4 tetrahedra with V − 5 gluings is a tree. All corners other than v lie on the border sphere. An inner edge would lie in no tetrahedron of K, but all pairs are edges of K. The fan is the ring of the border corner u in this ball, a disc whose border is the ring of vu, and an inner corner of it would give an inner edge. ∎

(That the picture at a corner has this form when all edges are present is due to Perles; see section 9.)

**Lemma 2 (signs).** An inner triangle of N_v is negative from exactly one of its two sides (*negative from T* means that λ is negative for the face v + triangle of v + T). For a border triangle the sign is that of the surface tetrahedron. Hence, over all hole pairs: their number is V(V − 4); Σz = V(V − 5) + 4q; Σ(j − 2) = −2V; and the number of hole pairs with j = 1 is 2E₃.

*Proof.* The two tetrahedra at an inner triangle induce opposite orientations on it. A negative surface tetrahedron is a negative border face at each of its four corners. Σj = 2(V − 5) at each corner. If j = 1, the three border triangles of T share a corner u, and T is the only tetrahedron of the fan at (v, u); so this fan has one triangle and vu has degree 3. Conversely an edge of degree 3 has a fan of one triangle at each end. ∎

### 3.2 The exact price formula

Let D = A₁ + q/2 and π(L) = 24/(L(L+1)(L+2)(L+3)(L+4)). So π(1), π(2), π(3) = 1/5, 1/30, 1/105.

**Lemma 3 (exact, for every map).** For V ≥ 6

2V² − 12d = (17/2)V − 9/2 + (5/2)q + Σ_(hole pairs) def + (3/2) Σ π(level),

where the last sum runs over all pairs (T, v) of every level for which T + v is even.

*Proof.* *Step 1.* For a corner v let d_v be the degree of the map of the ring sphere of v that one sees when one looks along w_v (the quotient of ℝ⁴ by the line of w_v). Computed at the image of u, it is the signed number of tetrahedra at v whose three coefficients other than that of v are positive. Sum over v: a tetrahedron with no negative coefficient counts four times, one with exactly one negative coefficient counts once. So Σ_v d_v = 4d + A₁. In particular A₁ does not depend on u, and exchanging u and −u gives A₃ = A₁. (These identities are known: Hattori and Masuda 2003, see section 10.)

*Step 2.* The ring sphere of v is, as a signed sum of triangles, the sum of the borders of the hole tetrahedra. So d_v = Σ t(T) over N_v, where t = 1 if the four λ_i, i in T, are all positive, −1 if all are negative, and 0 otherwise. (Four vectors in 3-space, any three independent, surround the origin exactly if the four signs agree.) With s the sum of these four signs, one checks for a = 0, …, 4 that def = z/2 + (3/4)s − 3t. The sum of s over N_v is the signed number of surface tetrahedra at v, because inner triangles cancel; so Σs = 4(F − 2q) over all hole pairs. With Lemma 2

Σ def = (V(V − 5) + 4q)/2 + 3(V(V − 3)/2 − 2q) − 3(4d + A₁),

and this is 7V + (5/2)q + 3D + Σ def = 2V² − 12d.

*Step 3.* Take out a corner v. As signed sums, K minus the surface of the hull of the others is the sum of the borders of the simplices v + T, T in N_v. So A₁ and the signed number σ = F − 2q of tetrahedra change by the sums of the values for these borders, while F changes by V − 2. For one simplex with a′ positive signs σ = 2a′ − 5 and A₁ = 1, 1, 0, 0, −1, −1 for a′ = 5, 4, 3, 2, 1, 0 (apply Step 1 to the simplex), so 1/2 + 2A₁ − σ/2 is 1 if a′ is even and 0 if it is odd. Since 2D = 2A₁ + (F − σ)/2, and there are V − 4 simplices,

2D(K) − 2D(without v) = 1 + (number of hole pairs (v, T) with v + T even).

*Step 4.* Put the corners in a random order and let them enter one by one. For the first five corners 2D = 2 + [the simplex is even]. Add Step 3 for the corners 6, …, V. A pair (T, v) with v in B, |B| = L, is counted when v enters exactly if the four corners of T come before v and v comes before the rest of B; this has probability 4!(L − 1)!/(L + 4)! = π(L). (For the fifth corner this is the term of the simplex.) So 2D = V − 3 + Σ π(level) over the even pairs. Insert this into Step 2. ∎

All terms on the right that depend on the map are ≥ 0. So for V ≥ 6 we have 12d ≤ 2V² − 8.5V + 4.5, and the same for −d after a reflection. This is the bound 1/6 for these shapes. To do better one has to show that something of order V² is always paid.

**Prices.** We use the unit U = 1/70. A negative surface tetrahedron costs 5/2 = 175 units. An even hole pair costs at least 3/10 = 21 units, and def adds 70·def units. An even pair of level 2 costs 1/20 = 3.5 units, one of level 3 costs 1/70 = 1 unit. A hole pair that has neither pattern (5) nor pattern (1) costs at least 21 units.

### 3.3 The ball between the two fans

**Lemma 4.** Let V ≥ 7 and let pq be an edge of degree k ≥ 4. Let W be the set of the 4-sets with exactly p and q beyond them. Then W consists of k − 3 tetrahedra with corners on the ring, glued along k − 4 triangles in the form of a tree, and its border is the union of the two fans at (p, q) and (q, p). Each tetrahedron abcd of W (a, b, c, d in circular order) has one of ac, bd as an inner side of one fan and the other as an inner side of the other fan.

*Proof.* (i) *Number.* The hole of q in the full shape has V − 4 tetrahedra, of which k − 2 contain p. The hole of q in the shape without p has V − 5. It consists of those of the first hole that do not contain p, and of W. So |W| = V − 5 − (V − 4 − (k − 2)) = k − 3.
(ii) *Corners.* Let x be a corner not on the ring. No surface tetrahedron contains p, q and x, so the edge qx has the same ring with and without p, and its two fans at (q, x) have equally many triangles. No hole tetrahedron at q contains both p and x, because the fan at (q, p) has only ring corners. So the first fan is contained in the second and they are equal. Hence no tetrahedron of W contains x.
(iii) *The two fans share no inner side.* Suppose cc′ is an inner side of both. Look along the line cc′: the surface at the edge cc′ becomes a convex polygon, whose corners are the ring corners of cc′. As cc′ is an inner side of the fan at (p, q), the triangle qcc′ is an inner triangle of the hole at p: it is not in K but it is on the surface after p has been removed. In the same way pcc′ is not in K. So neither p nor q is a corner of the polygon. Then removing p does not change the polygon, and q does not become a corner. Contradiction. For k ≥ 4 every fan triangle has an inner side, so the fans have no common triangle and together form a 2-sphere with 2(k − 2) triangles on the ring corners.
(iv) *Border.* Count triangles modulo 2. The hole of q without p is bounded by the ring sphere of q without p; the hole of q is W's complement in it together with the tetrahedra p + f, f in the fan at (q, p), and is bounded by the ring sphere of q. The two ring spheres of q differ by the cone from p over the ring of pq and by the triangles t for which q + t is a hole tetrahedron at p, that is, by the fan at (p, q). The border of the cones p + f is the fan at (q, p) plus the cone from p over the ring. Adding up, the border of W is the sum of the two fans. In the hole of q without p every triangle lies in at most two tetrahedra. So exactly the 2(k − 2) fan triangles lie in one tetrahedron of W, and (4(k − 3) − 2(k − 2))/2 = k − 4 triangles are glued. W is part of the tree of Lemma 1 (without p). A part of a tree with k − 3 nodes and k − 4 gluings is connected, so it is a tree.
(v) In a tree of tetrahedra with 4 + (k − 4) corners every gluing brings a corner of its own, so all edges stay on the border. So each of the six edges of abcd is a ring side or an inner side of exactly one fan. The two diagonals ac and bd cross in the ring polygon, so they belong to different fans. ∎

## 4. Proof of Theorem 51.1

The **star** of an edge pq of degree k ≥ 4 is the pair of its two fans together with the tree W. A hole pair (v, T) is seen in the stars of the edges vt, t in T, that have degree ≥ 4. Let N = V(V − 1)/2 − E₃ be the number of stars.

### 4.1 Clean pairs, kinds and weights

A hole pair is **clean** if it has pattern (5), or pattern (1) with its three negative faces all inner. A fan triangle is clean if its pair is. A clean triangle T = q + t of the fan at (p, q) has a *kind*, given by its pattern, its number of inner sides, and whether its *hidden face* p + t is a surface tetrahedron:

| symbol | pattern | inner sides | hidden face |
|---|---|---|---|
| m (a *mark*), u | (5) | 1 | in the surface, not |
| a1, a2 | (5) | 2 | in the surface, not |
| bs, bi | (5) | 3 | in the surface, not |
| M | (1), the positive corner in t | 2 | not |
| b2 | the same | 3 | not |
| Xb, h | (1), the positive corner is q | 3 | in the surface, not |

Every triangle that is not clean gets the symbol OM. The same symbols stand for real numbers, the **weights**. There are four further numbers al, be, de, c0. All are in units of 1/70. For a mark with tip c the edge pc has degree 3.

**What a hole pair shows in its four stars.** Pattern (5) with j = 1: three marks (the fourth edge has degree 3). With j = 2: two u and two a1. With j = 3: one bs and three a2. With j = 4: four bi. Clean pattern (1) with j = 3: one Xb and three M. With j = 4: one h and three b2.

**The weights must obey the budgets of clean pairs**

3m ≤ al − de − c0/2; 2u + 2a1 ≤ al; bs + 3a2 ≤ al + de; 4bi ≤ al + 2de; Xb + 3M ≤ al + 3be + de; h + 3b2 ≤ al + 3be + 2de,

**and the budgets of pairs that are not clean**: OM ≥ 0, and for every possible (sign of λ_v, a, j, n) with j ≥ 1

4·OM ≤ al + be·z + de(j − 2) − (c0/2)[j = 1] + 70·def + 21[even] − 4r + n(151 − 4be)/4.

Here n is the number of negative surface faces of v + T that contain v, so n ≥ max(0, z − j); r = 0 for pattern (1) with n ≥ 1, and r = 1 if the pattern is neither (5) nor (1). (The case j = 0 cannot occur, since N_v is a tree with at least three tetrahedra. It has to be left out: for the second certificate the inequality with j = 0 is false.)

### 4.2 Broken rules and their charges

*Broken facts of the star pq* (all corners named are corners of the shape, the ring is that of pq):

- **F0:** a negative surface tetrahedron T that contains exactly one of p, q and whose other three corners are on the ring. Charge 6 units, given as 3 units to each of at most two places (4.3).
- **F1:** a hole pair (c, T) with neither pattern (5) nor pattern (1), with exactly one of p, q in T, the other end not in T + c, and the four other corners of T + c on the ring. Charge 1 unit.
- **F2:** four ring corners T with exactly p and q beyond, and (T, p) even or (T, q) even. Charge 3 units for each of the two.
- **F3:** four ring corners T with exactly p, q and one ring corner c beyond, and (T, c) even. Charge 1 unit.

**Lemma 5.** No fact is charged beyond its price. In all stars together an F2 or F3 fact is charged at most 3 ≤ 3.5 or 1 ≤ 1 units, an F1 fact at most 4 units, and a negative surface tetrahedron at most 24 units.

*Proof.* For F2 and F3 the edge pq is determined: {p, q} is the set beyond T, or that set without c. For F0 let e be the end in T, four choices. The other end x is joined to the three corners of T − e in the ring sphere of e, and T − e is a face of this sphere. If two corners x had this property, a third point put into the face T − e and joined to its corners would give a planar drawing of K₃,₃. So there is at most one x for each e, at most four stars, and 4·6 = 24 units. For F1 the same argument is used in the ring sphere of e in the shape without c, where T is a surface tetrahedron and the triangles e + x + y with y in T − e are still on the surface. ∎

For a star let

G(pq) = −c0 + (sum of the weights of its fan triangles) + (charges of its broken facts).

**Lemma 6.** If the budgets hold and al + be = c0/2 − ε, and G ≥ 0 for every star, then

70(2V² − 12d) ≥ εV² + V(595 + 4al + 5be + 2de − c0/2) − 315.

*Proof.* Put W(v, T) = al + be·z + de(j − 2) − (c0/2)[j = 1]. By Lemma 2, and since N = V(V − 1)/2 − E₃,

Σ W − c0·N = −εV² − V(4al + 5be + 2de − c0/2) + 4be·q.

By the budgets the weights of all fan triangles add up to at most Σ W plus the following parts of the prices of broken rules: for each pair that is not clean 70·def + 21[even] − 4r, and (151 − 4be)/4 for each negative surface face at a corner. The 4r pays the F1 charges of that pair. Each negative surface tetrahedron is counted at its four corners, so it pays 151 − 4be here, 24 for F0 and 4be for the term 4be·q above: together 175, its price. F2 and F3 are paid by the pairs of level 2 and 3. So 0 ≤ ΣG ≤ −εV² − V(4al + 5be + 2de − c0/2) + (total price), and by Lemma 3 the total price is at most 70(2V² − 12d − 8.5V + 4.5). ∎

### 4.3 The place of a broken fact in the tree

**Lemma 7.** For a ring corner c let S_c be the tetrahedra of W that contain c; they form a connected part. Let C be a set of ring corners with |C| ≥ 4. Then some tetrahedron n(C) of W lies in every connected part O of W whose corners include C. For |C| = 3 there are one or two tetrahedra such that every such O contains at least one of them.

*Proof.* If two of the S_c are disjoint, every O contains the path between them. Otherwise the S_c, c in C, meet in pairs and so have a common tetrahedron (Helly's property of parts of a tree). It contains C, so |C| ≤ 4, and for |C| = 4 it is the only one. O and the S_c meet in pairs, so they too have a common tetrahedron, which must be that one. For |C| = 3 at most two tetrahedra contain C, and O contains one of them by the same reason. ∎

F1, F2 and F3 name at least four ring corners C: put their charge on n(C). F0 names three: put 3 units on each of the at most two places. The **damage** of a tetrahedron of W is the sum of the charges put on it. So the damages of a star add up to at most its charges.

### 4.4 The finite statement

**Labels.** Write a tetrahedron of W as abcd in circular order, ac an inner side of one fan and bd of the other. Each of its four faces is either glued to another tetrahedron of W or a border triangle, that is, a triangle of the fan whose inner side it contains. Its label says: for each of the sides ab, bc, cd, da whether it is a ring side or an inner side of the fan at (p, q) or of the fan at (q, p); for every inner side cc′ from which of its two fan triangles it is negative (equivalently the sign of the tetrahedron p q c c′ seen from here); for each face t the signs of p + t and q + t; the kinds of its clean border triangles. On a glued triangle both sides must agree.

**Patterns.** A *pattern* is a connected part of such a tree with some listed objects (kinds of clean border triangles, border triangles with hidden face in the surface, marks, ring sides) and a price ρ in {1, 2, 3}. First certificate: **149 patterns** (130 of price 1, 8 of price 2, 11 of price 3), file [data/CERT1-patterns.txt](data/CERT1-patterns.txt). Second certificate: **114 patterns** (104, 6 and 4), file [data/CERT2-patterns.txt](data/CERT2-patterns.txt). They have 5 to 9 ring corners. The format is explained in section 4.6.

**(P-price)** *If a listed pattern occurs in a real star on a connected part O of W, and all border triangles at the tetrahedra of O, listed or not, are clean, then the damages on O add up to at least ρ. The same holds with price 3 for a single tetrahedron with an excluded label.*

*Excluded labels.* The label of a tetrahedron abcd is excluded if no choice of the sign of det(w_a, w_b, w_c, w_d) makes both (abcd, p) and (abcd, q) odd and satisfies the relations (V) below for the corners p, q, a, b, c, d. As (V) always holds, an excluded label in a real star means a broken fact F2 at abcd itself, with charge 3. So this part of (P-price) is proved. The rest is the part about patterns.

For a pattern this is a statement about signs of finitely many named corners: p, q and the ring corners of the pattern. Write X_c = (1, x_c) in ℝ⁵ for the position x_c of c. *Unknowns:* g = the sign of det(X_a, …, X_e) for every five named corners and χ = the sign of det(w_a, …, w_d) for every four. In a simplex (s₀, …, s₄) the face opposite s_i has the sign (−1)^i·g(S)·χ(S − s_i), up to one common sign. *Relations*, all true for real points and vectors:
- (V) for six named corners the three signs χ(abcd)χ(abef), −χ(abce)χ(abdf), χ(abcf)χ(abde) are not all equal (the three-term relation of determinants);
- (G1) the same for the X_c with three common corners: g(abcde)g(abcfh), −g(abcdf)g(abceh), g(abcdh)g(abcef) are not all equal;
- (G2) for six named corners exactly three of the signs (−1)^i·g(S − s_i) are positive (the split 3 and 3);
- (G3) g(p q c c′ c″) = +1 for ring corners in circular order.

*Facts.* A fact is a 4-set T with the set B of all corners beyond it. Only facts are used in which T and B are among the named corners. Whether an unnamed corner e could also be beyond T is decided by a second sign question: e is added with unknown signs, subject to (G1), (G2) and to the known surface, hole and W tetrahedra; the fact is used only if e is forced to the other side. The allowed facts are: the kinds listed; pattern (5) or (1) for every fan triangle at a tetrahedron of O; the positive sign of p q c c′ where a listed triangle lies on cc′; and F0 to F3 with their charges. (P-price) says: there is no choice of signs in which the broken facts F0 to F3 have total charge below ρ. By Lemma 7 the charges of F1, F2 and F3 lie on O, and of the 6 units of an F0 fact at least 3 do; as ρ ≤ 3, this is enough.

**(H)** *Take every tree with labels as above, of every size k − 3 ≥ 1, whose border triangles may be clean or not clean, and whose tetrahedra carry a damage in {0, 1, 2, 3}, such that, among the tetrahedra all of whose border triangles are clean, no listed pattern occurs with total damage below its price and no excluded label occurs with damage below 3. Then −c0 + (sum of the weights) + (sum of the damages) ≥ 0.*

At a border triangle that is not clean nothing is assumed: its weight is OM, every side and every sign is admitted, and its tetrahedron belongs to no occurrence of a pattern. For k = 4 there is one tetrahedron and each fan has two triangles; the inner side of a fan is negative from one of them, which is therefore not clean. So the total is at least −c0 + 2·OM + 2·min(m, u, OM).

> **Proposition 8.** If the budgets, al + be = c0/2 − ε with 0 < ε ≤ 70, 595 + 4al + 5be + 2de − c0/2 ≥ 45, (P-price) and (H) hold, then |d| ≤ (1/6 − ε/840)V² for all V ≥ 7.

*Proof.* Let d > 0; for d < 0 reflect the vectors. Take a real star and write its tree with its true labels, with one exception. If cc′ is a ring side and the surface tetrahedron p q c c′ is negative, then both fan triangles on cc′ have a negative surface face, so they are not clean (in pattern (5) no face is negative, and in a clean pattern (1) the negative faces are inner). Such a side is written, along the whole chain of tetrahedra at cc′, as an inner side of the fan at (p, q), negative towards its end at p. A listed object never says that a side is inner, so no pattern appears by this change; ring sides are only lost. The exclusion of a label uses only its signs, and the signs are the true ones before and after this change, so no excluded label with damage below 3 appears either. Give each tetrahedron the damage min(3, true damage). Damages only become smaller, and a part with true total damage ≥ ρ keeps at least ρ, as ρ ≤ 3. By (P-price) no pattern occurs with total damage below its price. So (H) applies and gives G ≥ 0. Lemma 6 gives 70(2V² − 12d) ≥ εV² + 45V − 315 ≥ εV² for V ≥ 7. Divide by 840. (The assumption ε ≤ 70 is there for the way in which Lean treats V = 7; it holds with a wide margin.) ∎

### 4.5 The two certificates

Weights in units of 1/70 (files [data/CERT1-weights.json](data/CERT1-weights.json), [data/CERT2-weights.json](data/CERT2-weights.json)):

| | first certificate, Theorem 51.1(b) | second certificate, Theorem 51.1(a) |
|---|---|---|
| ε | 32347/2500000 | 523987/20000000 |
| c0 | 888803/1000000 | −31293941/10000000 |
| al | 46824679/10000000 | 15382337/10000000 |
| be | −10627513/2500000 | −31291301/10000000 |
| de | 26507053/10000000 | 54760403/10000000 |
| m | 264559/500000 | −791039/1000000 |
| u | 988651/1000000 | −1857823/10000000 |
| a1 | 541033/400000 | 9548987/10000000 |
| a2 | 17129061/10000000 | 447273/312500 |
| M | −10729117/10000000 | −2351/4000 |
| Xb | −22011079/10000000 | −381167/625000 |
| h | −18114079/10000000 | −46879/156250 |
| b2 | −3192433/10000000 | 11343163/10000000 |
| bs | 1097227/500000 | 27204521/10000000 |
| bi | 12479847/5000000 | 31225783/10000000 |
| OM | 3618799/1250000 | 36567207/10000000 |

[code/check_budgets.py](code/check_budgets.py) checks all budgets, the side conditions and k = 4 in exact fractions; ε₁/840 = 1.5403·10⁻⁵ and ε₂/840 = 3.1189·10⁻⁵.

**(P-price)** was decided by a satisfiability solver, pattern by pattern: 149 of 149 and 114 of 114 are impossible below their price. With the price raised by 1, the 110 patterns of the second list with ρ < 3 all become possible, so the test is not empty.

**(H)** is a dynamic program over all trees. Root the tree at a tetrahedron with at most one neighbour. A *state* describes what the part behind a glued triangle passes on: the label of that triangle and its third side, the partial occurrences of patterns that end there with the damage they have so far, and the least total weight and damage of a part that ends in this way. Starting from single tetrahedra, combine states until no new or cheaper state appears. This fixed point covers every degree k at once. *Result.* First certificate: least total 9116·10⁻⁷ > 0. Second certificate: least total 2515·10⁻⁷ > 0, taken at degree 5; one run reached the fixed point in round 31 with 3,172 states, and a direct enumeration without states gives the same least totals for k = 5, …, 9.

With Proposition 8 this proves Theorem 51.1. ∎

*How the lists were found.* A linear program for the weights and the dynamic program for (H) were run by turns. Each tree that stopped the linear program was searched for a part that contradicts the sign rules, and that part became a pattern.

### 4.6 Format of the pattern files

`nodes n a,b,c,d …`: ring corners 0, …, n − 1 in circular order (between them unnamed ring corners may lie) and the tetrahedra of the part, ac an inner side of the fan at q, bd of the fan at p. `rho r`: the price. `T s x y z kind`: xyz is a clean triangle of the fan at s, with kind `*` (any clean), `5`, `X` (pattern (1), positive corner the other end) or `1:c` (pattern (1), positive corner c). `H s x y z`: the same, with hidden face s + xyz in the surface. `M s c l r`: a mark with tip c and ring neighbours l, r. `S x y`: xy is a ring side. A side that lies in listed triangles of both fans is a ring side too. All rotations, reflections and the exchange of p and q are included.

## 5. Proof of Theorem 51.2

### 5.1 Edges of degree 3

**Lemma 9 (shadow picture).** vu | xyz holds if and only if for every other corner w the split of {w, v, u, x, y, z} is {w, v, u} | {x, y, z}. Hence an edge of degree 3 keeps degree 3, with the same link triangle, in every smaller set of corners that contains these five.

*Proof.* Write w in barycentric coordinates of the simplex vuxyz. Let vu | xyz. The hyperplanes of vuxy, vuyz, vuzx support the shape, so the coordinates of z, x, y at w are positive. The fan at (v, u) is the single triangle xyz, so uxyz is a hole tetrahedron at v: v is alone beyond it, and w is on the other side, so the coordinate of v is negative. In the same way that of u is negative. So w, v, u stand on one side of the affine dependence and x, y, z on the other. Conversely, if the split is this one for every w, the three hyperplanes support the shape and close up around vu. ∎

**Lemma 10.** For V ≥ 6, two edges of degree 3 never lie in one surface triangle. So a surface tetrahedron holds at most two edges of degree 3, and if two, they are opposite.

*Proof.* Let vu and vw have degree 3 and vuw be a surface triangle. In the ring sphere of v, u and w are neighbours, both with three neighbours. If a, b are the other two neighbours of u, then uwa, uwb, uab are its triangles, so w has the neighbours u, a, b, and its third triangle is wab. These four triangles close up, so v has only four neighbours. But it has V − 1 ≥ 5. ∎

**Count.** Let m_i be the number of surface tetrahedra with i edges of degree 3. Then m₀ + m₁ + m₂ = F and 3E₃ = m₁ + 2m₂, so

**3E₃ = F − m₀ + m₂.** (5.1)

A surface tetrahedron with two edges ab, cd of degree 3 is the same as "cd is a side of the link triangle of ab and has degree 3"; it is found twice, from ab and from cd. So 2m₂ is the number of pairs (an edge of degree 3, a side of its link triangle of degree 3).

### 5.2 The rule and the bound

> **Rule R2 (V ≥ 7).** If vu | xyz and vw | xyz′, then uw does not have degree 3.

**Corollary R1 (V ≥ 7).** The link triangle of an edge of degree 3 never has all three sides of degree 3.

*Proof from R2.* Let vu | xyz with xy | vua, xz | vuc, and yz of degree 3. If a ≠ c, then xy and xz are two edges of degree 3 at x whose link triangles share v and u, so by R2 yz does not have degree 3. If a = c, then in the ring sphere of x the corners y and z have the same three neighbours v, u, a; the six triangles at y and z close up, so x has five neighbours and V = 6. Contradiction. ∎

*Proof of Theorem 51.2 from R1.* By R1 every edge of degree 3 has at most two link sides of degree 3, so 2m₂ ≤ 2E₃. With (5.1), 3E₃ ≤ F − m₀ + E₃, so E₃ ≤ (F − m₀)/2 ≤ F/2 = V(V − 3)/4. ∎

(The bound uses convexity: there are triangulated 3-spheres on 11 and 12 corners with 23 and 28 edges of degree 3, above the values 22 and 27. It needs all edges present: a shape with 10 corners and 5 missing pairs has 20 edges of degree 3, above 17.5. For V = 6 it is false.)

### 5.3 Proof of rule R2

**The corners are different.** Clearly w is not x or y, which are on the ring of vw. If w = z, then vuw is a surface triangle with two edges vu, vw of degree 3, against Lemma 10; the same for u = z′. If z = z′, then in the ring sphere of v the corners u and w have the same three neighbours, so v has five neighbours and V = 6. So v, u, w, x, y, z, z′ are seven different corners. If uw had degree 3, let t be its link triangle. v is not in t, since vuw is not a surface triangle.

For a corner s and five other corners Q let **P_s(Q)** be the two corners of Q that are on the side of s in the split of {s} + Q.

**Lemma 11 (seven corners).** Seven corners of a shape with all edges have a circular order c₀, …, c₆ such that for every i the split of the six others is alternating: going round, the corners belong to the two groups by turns.

*Proof.* The affine dependences of the seven points form a plane. Write them as (⟨c, g_i⟩)_i with c in ℝ² and vectors g_i in ℝ². The dependence that vanishes at i belongs to c perpendicular to g_i and is the dependence of the other six, so corner j is in the group given by the side of the line of g_i on which g_j lies. Here g_i ≠ 0, because the other six points span ℝ⁴ and so some dependence does not vanish at i; and no g_j lies on the line of g_i, since else five points would lie on a hyperplane. All edges are present, so each line has three of the other g_j on each side. Write g_j = s_j r_j(cos θ_j, sin θ_j) with r_j > 0, s_j = ±1 and 0 ≤ θ₁ < … < θ₇ < π. With n_i = (−sin θ_i, cos θ_i), ⟨n_i, g_j⟩ has the sign s_j for j > i and −s_j for j < i. So N_i = #{j > i : s_j = +} + #{j < i : s_j = −} = 3 for all i, and N_(i+1) − N_i = [s_i = −] − [s_(i+1) = +] = 0 gives s_(i+1) = −s_i. So for fixed i the signs alternate for j < i and for j > i, and also from i − 1 to i + 1, where they are −s_(i−1) and s_(i+1) = s_(i−1). ∎

**Lemma 12.** In this order c_i c_j has degree 3 among the seven corners exactly if j = i ± 2, and then the link triangle of c_i c_(i+2) is {c_(i−1), c_(i+1), c_(i+3)}.

*Proof.* Two corners of an alternating hexagon are in one group exactly if they are an even number of steps apart. *If:* the two corners outside c_i, c_(i+2) and the three link corners are c_(i+4), c_(i+5). Leaving out either of them, the hexagon splits the other one with c_i, c_(i+2) against the three link corners; use Lemma 9. *Only if:* Lemma 9 needs c_i and c_j in one group whenever one of the two outside corners is left out. For j = i + 1 they remain neighbours, so never. For j = i + 3 the short arc between them must lose one corner each time, so both outside corners are c_(i+1), c_(i+2); but leaving out c_(i+2), the corner c_(i+1) is next to c_i and so not in its group. ∎

**Corollary 13.** If vu | L and S is a set of seven corners containing v, u and L, then in the circular order of S the corners v, u are two steps apart, the corner between them is in L, and the other two corners of L are their outer neighbours. (Lemmas 9 and 12.)

*Consequence.* The seven corners v, u, w, x, y, z, z′ have the order u x v y w z′ z, up to exchanging the names x and y: both neighbours of v lie in {x, y, z} and in {x, y, z′}. Here u and w are three steps apart, so uw does not have degree 3 among them. **So R2 holds if t lies in {x, y, z, z′}** (4 cases).

**Lemma 14 (exchange).** Let kk′ | L and let p₁, p₂ be two further corners. Then P_k(L + p₁ + p₂) and P_k′(L + p₁ + p₂) each consist of one corner of L and one of p₁, p₂, and they are disjoint.

*Proof.* By Corollary 13 the order is l₁ k l₂ k′ l₃ o₁ o₂ with {o₁, o₂} = {p₁, p₂}. Without k′ the groups are {l₁, l₂, o₁} and {k, l₃, o₂}; without k they are {l₁, k′, o₁} and {l₂, l₃, o₂}. ∎

**Lemma 15.** For corners s, s′ and five others Q, the pairs P_s(Q) and P_s′(Q) are equal, meet in one corner, or are disjoint according as s, s′ are 1, 3 or 2 steps apart in the circular order of {s, s′} + Q. So they are disjoint exactly if ss′ has degree 3 among these seven corners.

*Proof.* Order s s′ k₁…k₅: both pairs are {k₂, k₄}. Order s k₁ s′ k₂…k₅: {k₂, k₄} and {k₃, k₅}. Order s k₁ k₂ s′ k₃ k₄ k₅: {k₂, k₄} and {k₁, k₄}. Then Lemma 12. ∎

**Lemma 16.** Let vu | xyz and vw | xyz′, n any corner other than the seven, and Q_n = {x, y, z, z′, n}. Then P_u(Q_n) and P_w(Q_n) meet, and either n is in both, or z′ is in P_u(Q_n) and z in P_w(Q_n). So uw does not have degree 3 among {u, w} + Q_n.

*Proof.* Use Lemma 14 for vu (link xyz, outside z′, n) and for vw (link xyz′, outside z, n). P_v contains exactly one of z′, n and exactly one of z, n. So P_v is {x, n}, {y, n} or {z, z′}. If P_v = {z, z′}, then in both exchanges the outside corner of the other pair is n: P_u and P_w both contain n. If P_v = {l, n} with l one of x, y and l′ the other, then P_u is {l′, z′} or {z, z′} and P_w is {l′, z} or {z′, z}; every combination meets. The last sentence is Lemma 15. ∎

**Six more cases.** If t has exactly one corner n outside {x, y, z, z′}, then by Lemma 9 uw has degree 3 among {u, w} + Q_n, against Lemma 16. **So R2 holds for these t.**

**Four cases: t = τab with τ in {x, y, z, z′} and a, b other corners.** Let J = {x, y, z, z′, a, b}, and let O = J − {τ, a, b}, three corners. Put k = u, k′ = w, so kk′ | τab. By Lemma 16 with n = b and n = a, kk′ does not have degree 3 in {k, k′} + J − a nor in {k, k′} + J − b.

*Step 1.* For o in O, Corollary 13 gives the order of {k, k′} + J − o as l₁ k m(o) k′ l₃ o₁ o₂ with {l₁, m(o), l₃} = {τ, a, b} and {o₁, o₂} = O − o. Leave out x₀ in {a, b}. For x₀ = l₁, l₃, m(o) the split is {k, k′, o₁} | {m, l₃, o₂}, {l₁, m, o₁} | {k, k′, o₂}, {l₁, k′, o₁} | {k, l₃, o₂}. So each group holds exactly one corner of O − o, and k, k′ are in one group exactly if x₀ ≠ m(o).

*Step 2.* Let d(x₀) be the number of steps from k to k′ in the order of {k, k′} + J − x₀. It is not 2 (Lemma 12). Leaving out o from this order: if d(x₀) = 1, then k, k′ are never in one group; if d(x₀) = 3, they are in one group exactly if o lies on the short arc between them, which has two places. So the number of o with m(o) ≠ x₀ is 0 if d(x₀) = 1 and at most 2 if d(x₀) = 3. As m(o) is not both a and b, these numbers for a and b add up to at least 3. So both are 1 or 2, and d(a) = d(b) = 3.

*Step 3.* Write the order without a as k s₁ s₂ k′ l₁ l₂ l₃. By Step 1, for each o in O the split without a and o has one corner of O − o in each group. Of the ten ways to place O among the five places s₁, s₂, l₁, l₂, l₃ only {s₁, s₂, l₂}, {s₁, l₁, l₂}, {s₂, l₂, l₃} and {l₁, l₂, l₃} do this. The last has no o on the short arc and is excluded by Step 2. So l₂ is in O.

*Step 4: b is not on the short arc.* For {s₁, s₂, l₂} this is clear. Let O = {p₀, q₀, r₀} be at {s₁, l₁, l₂}, so the order is k p₀ X k′ q₀ r₀ Y with {X, Y} = {τ, b}; here m(q₀) = m(r₀) = a, as q₀, r₀ are not on the short arc. Without a and q₀ the split is {k, X, r₀} | {p₀, k′, Y}. Compared with Step 1 this gives the order Y k a k′ X p₀ r₀ without q₀, and in the same way Y k a k′ X p₀ q₀ without r₀. Suppose X = b. Then without q₀ and b the split is {τ, a, p₀} | {k, k′, r₀}, and without r₀ and b it is {τ, a, p₀} | {k, k′, q₀}. So in the order without b both q₀ and r₀ are on the short arc and fill it. But after q₀ is left out, r₀ is next to k and so not in its group. Contradiction. So X = τ and b is on the long arc. The case {s₂, l₂, l₃} is the same with k and k′ exchanged.

*Step 5.* By Lemma 15's proof P_k(J − a) = {s₂, l₂} and P_k′(J − a) = {s₁, l₂}. Neither contains b. In the same way P_k(J − b) and P_k′(J − b) do not contain a.

*Step 6: for s = k or for s = k′ the pairs P_s(J − a) and P_s(J − b) are disjoint.* Let A | B be the split of J. Read the order of {s} + J from s in the direction in which the next corner is in A: s h₁ … h₆. Then h₁, h₃, h₅ are in A and h₂, h₄, h₆ in B. Name the places u_A = h₁, m_A = h₃, i_A = h₅, i_B = h₂, m_B = h₄, u_B = h₆. For a corner at one of these places, P_s(J − corner) is

| corner left out at | u_A, i_B | m_A, m_B | i_A, u_B |
|---|---|---|---|
| P_s | {m_A, i_A} | {i_A, i_B} | {i_B, m_B} |

(places for s). We know: P_k(J − o) and P_k′(J − o) are disjoint for the three o in O (Lemmas 9 and 15), and P_k(J − x₀), P_k′(J − x₀) meet in exactly one corner for x₀ = a, b (Step 2 and Lemma 15). The places for k′ of the corners, given by their places for k, are a pair of permutations of {u, m, i}, one for A and one for B: 36 cases. In only two of them there are at least three corners with empty intersection and two others with an intersection of one corner. In the first (u → m, m → i, i → u on both sides) the two corners with one-point intersections are at u_A and u_B for k: these are a and b, and P_k(J − a) = {m_A, i_A}, P_k(J − b) = {i_B, m_B} or the other way round, disjoint. In the second (u → i, m → u, i → m on both sides) they are at m_A, m_B for k, which are u_A, u_B for k′, so P_k′(J − a) and P_k′(J − b) are disjoint. (The 36 cases are intersections of sets with two elements; [code/check_R2.py](code/check_R2.py) goes through them.)

*End.* Lemma 16 with n = b and n = a and Step 5 exclude "n in both": P_u(J − a) and P_u(J − b) both contain z′, and P_w(J − a) and P_w(J − b) both contain z. This contradicts Step 6. **So R2 holds in these four cases.** (Here J − a = Q_b and J − b = Q_a.)

**The last case: t = abc with three other corners.** Let J₇ = {a, b, c, x, y, z, z′}. We know:
- (D) for every two corners e, e′ of {x, y, z, z′}, P_u and P_w of {a, b, c, e, e′} are disjoint (Lemmas 9 and 15);
- (E) for n = a, b, c: P_u(Q_n) and P_w(Q_n) meet, and n is in both, or z′ is in P_u(Q_n) and z in P_w(Q_n) (Lemma 16).

Both speak only about splits inside {u} + J₇ and inside {w} + J₇, two sets of eight corners with J₇ in common. By Lemma 11 every seven of eight corners have a circular order, and two such orders give the same split on common six corners. *Finite check.* A fixed heptagon has exactly 91 extensions by one further corner that are consistent in this sense. The seven names can be put on the heptagon in 360 ways, up to rotation and reflection. Among all 360·91·91 = 2,981,160 combinations none satisfies (D) and (E). It takes a few seconds; [code/check_R2.py](code/check_R2.py) is a program for it. **So R2 holds in this case too**, and with it Theorem 51.2. ∎

(4 + 6 + 4 + 1 = 15 cases. The last one is the only step of this section that needs a computer.)

## 6. Proof of Theorem 51.3

Let every two corners be joined, 12d = 2V² − 12ηV² with η → 0. Put r = V(V − 3)/4 − E₃ ≥ 0 (Theorem 51.2). It is enough to show r ≥ (1/3600 − o(1))V². The second claim follows then: Σ_k k·n_k = 6F and Σ_k n_k = F + V give

Σ_(k=4..8) (9 − k)n_k = Σ_(k≥10) (k − 9)n_k + 9V + 6r,

and edges of degree 4 and 6 are few (step 3 below).

**Step 1: four rules hold almost everywhere.** For each fixed L, up to C_L·ηV² exceptions:
- (i) surface tetrahedra are positive;
- (ii) hole pairs have pattern (5) or (1);
- (iii) pairs (T, v) of level L are odd;
- (iv) for a corner g: a 4-set T that does not contain g, with L corners beyond it, g not among them, is positive, seen from the shape without the corners beyond it, exactly if the coefficients of w_g in the four vectors of T have an even number of negative signs. (Exceptions for each fixed g.)

*Proof.* By Lemma 3 the sum of all prices is at most 12ηV². This gives (i), with q ≤ 4.8ηV², (ii) and (iii), since the price of each exception is a positive constant that depends on L only. For (iv): D = (A₁ + A₃ + q)/2 is, for every u, half the number of positive tetrahedra with an odd number of negative coefficients plus half the number of negative tetrahedra with an even number. So all its terms are ≥ 0. By Step 3 of the proof of Lemma 3 D does not grow when corners are removed, and D ≤ 4ηV² for the full shape. Choose a random half of the corners. A 4-set T with L corners beyond is a surface tetrahedron of the smaller shape with probability about 2^(−4−L). Take u = w_g, moved a little. If (iv) fails for T, then T adds 1/2 to D of the smaller shape. So the number of exceptions is at most about 2^(L+5)·4ηV². ∎

*Consequence.* Consider edges f = pq of degree at most 12 and the 4-sets T that contain an end of f and otherwise only ends and ring corners of f. One such T belongs to at most 14 edges f: at most 6 with both ends in T; and if only p is in T, then q is joined to the three other corners in the planar ring sphere of p, so there are at most two q for each of the four choices of p. Below, (iii) and (iv) are used only for sides of T that hold no corner outside the star of f; the star has at most 14 corners, so only levels L ≤ 10 occur, and "all these T" is meant with these levels. So (i) to (iii) hold for all these T, up to O(ηV²) of these edges. For (iv) add up over all corners g: the pairs (f, g) for which (iv) fails for some such T number O(ηV³). An edge f for which every g outside its star fails uses up at least V − 14 such pairs, so there are only O(ηV²) such edges. So for all but o(V²) of these edges there is a corner g, outside the star of f, such that (i) to (iv) hold for all these T.

**Step 2: marks.** Let f = pq have degree k > 3 and ring c₁, …, c_k. Mark c_i with P if pc_i has degree 3, with Q if qc_i has degree 3, else with O. By Lemma 10 a corner has at most one mark and no two equal marks P P or Q Q are neighbours. For the tetrahedra at f let a, b, c, z be the numbers of those with two edges of degree 3, with one that touches f, with one opposite to f, and with none. Put

ψ(f) = 1 − z/6 − a/12 − c/4 − (5/48)b.

*The sum of ψ over all edges of degree > 3 is V.* A tetrahedron with two edges of degree 3 has four other edges, each touching both. In a tetrahedron with one edge of degree 3 four of the other edges touch it and one is opposite. So the sums of a, b, c, z are 4m₂, 4m₁, m₁, 6m₀. The number of edges of degree > 3 is F + V − E₃ = V + m₀ + (2/3)m₁ + (1/3)m₂ by (5.1). Subtract m₀ + m₂/3 + m₁/4 + (5/12)m₁.

*Most edges have simple marks.* Let N_i be the number of edges of degree 3 with exactly i link sides of degree 3; N₃ = 0 by R1 (V ≥ 7). As 2m₂ = N₁ + 2N₂ and E₃ = N₀ + N₁ + N₂, (5.1) gives 4r = 2F − 4E₃ = N₁ + 2N₀ + 2m₀. Call f *spoiled* if some tetrahedron at f holds no edge of degree 3, or if some tetrahedron at f holds an edge of degree 3 with at most one link side of degree 3. The first happens for at most 6m₀ edges. The three tetrahedra at an edge e of degree 3 have nine edges besides e. So at most 6m₀ + 9(N₀ + N₁) ≤ 36r edges are spoiled. If f is not spoiled, then z = 0, and next to every P there is a Q and next to every Q a P: an edge pc_i of degree 3 has the link triangle q c_(i−1) c_(i+1), two of its sides have degree 3, so at least one of qc_(i−1), qc_(i+1) has. So the ring word consists of runs of O and of alternating blocks PQPQ… of length at least 2. In such a word a is the number of neighbours P Q, c the number of neighbours O O, and b = k − a − c.

**Step 3: finite check.** Every tetrahedron at f takes away at least 1/12. So for k ≥ 13 and z = 0, ψ ≤ −1/12. For 4 ≤ k ≤ 12 list the words of Step 2 up to rotation, reflection and exchange of P and Q. Exactly 54 of them have ψ ≥ 0, and all others have ψ ≤ −1/24:

| k | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|
| words with ψ ≥ 0 | 4 | 3 | 6 | 6 | 9 | 10 | 11 | 4 | 1 |

(Counted again while this text was written.) *Claim: none of the 54 words occurs at an edge f for which the rules (i) to (iv) hold with some corner g.* For k = 4 and k = 6 this is true even without any marks: OOOO and OOOOOO are impossible, whatever the marks are.

*The check, for each word.* Named corners: p, q, the ring, g. Unknown signs: the orientations of all five named corners and the signs of all four of their vectors. Conditions: the three-term relations (V) and (G1); the split 3 and 3 for every six; the k tetrahedra at pq are on the surface and positive; for each mark the shadow picture of Lemma 9 for all named corners; and rules (i) to (iv) for every 4-set T that consists of ends and ring corners and contains p or q (never g), and for each side of it on which neither g nor any other corner outside the star can lie. Whether a further corner can lie there is decided by a second sign question with one more corner, as in 4.4; the orientations it needs are kept as a learned clause. A satisfiability solver finds all 54 cases impossible. Controls: without marks the degrees 5 and 8 are possible.

**Step 4: end.** Let n_bad be the number of edges of degree > 3 that are spoiled, or have degree at most 12 and no corner g as in Step 2, at most 36r + o(V²). For these ψ ≤ 1, for all others ψ ≤ −1/24. So with N = E − E₃ the sum is V ≤ n_bad − (N − n_bad)/24, hence n_bad ≥ N/25. By Theorem 51.2 N ≥ V²/4. So 36r + o(V²) ≥ V²/100 and r ≥ (1/3600 − o(1))V². Edges of degree 4 and 6 have no corner g by Step 3, so they number o(V²), and 4n₅ + 2n₇ + n₈ ≥ 6r − o(V²). ∎

(For degree 4 this can be seen by hand. A fan has k − 3 inner sides, each negative from exactly one triangle, and by (i) no border side is negative. A triangle of pattern (5) has no negative side, one of pattern (1) has two or three. So k − 3 is a sum of twos and threes, and k = 4 is impossible.)

## 7. The earlier theorem and its idea

Theorem 51.4 came first, earlier on the same day. Its proof has the same frame, with the number of broken rules in place of their price:

1. Near 1/6 the rules (i) to (iii) of section 6 hold up to O(ηV²) exceptions.
2. If all pairs are clean, the kinds of fan triangles, added over all edges of degree > 3, obey six linear relations. In the symbols of 4.1, and with N the number of these edges: u = a1; a2 = 3bs; M = 3Xb; b2 = 3h; N = Xb + h/2 − bs/2 − bi/4; u = 2Xb − 4bs − (3/2)bi, up to O(ηV²) + O(V). They follow from the list "what a hole pair shows in its four stars" and Lemma 2. The errors do not grow with the degrees of the edges.
3. One combination of these relations, F = −10 + 3.2u + 2.5a2 + 1.9M − 2.1Xb + 0.2h + 1.6b2 + 0.3bs + 2.3bi for one edge, is at least 1/10 on every clean star of every degree that contains none of 134 patterns and no excluded label. The sum of F over all edges is O(ηV²).
4. An occurrence of a pattern contains an exception to a rule. One exception serves a bounded number of occurrences, whatever the degrees are. So almost all stars contain none, N/10 ≤ O(ηV²), and η is at least a positive constant.

The constant 1.4·10⁻¹⁴ is so small because step 4 counts exceptions very roughly, with a factor of about 10¹². Section 4 replaces step 4 by exact prices. Its full text, with the list of the 134 patterns, is in the folder [theorem-51.4/](theorem-51.4/PROOF.md). A first list of 109 patterns was wrong: a program took a triangle that was glued on in a turned position for the same one. A separately written program found this, and the list was replaced.

## 8. What Lean covers

- **Theorem 51.1(a), the main result.** For every convex shape with V ≥ 7 corners in ℝ⁴, every two joined by an edge, corners and map in general position (no five corners on a hyperplane; the four image vectors of every surface tetrahedron independent, and the counting direction in no hyperplane spanned by three of them): |d| ≤ (1/6 − 523987/16800000000)V², which is a little better than 1/6 − 3.118·10⁻⁵. Here d is the signed count of tetrahedra over a general direction. No assumption is left; the axioms are Lean's three standard ones (propext, Classical.choice, Quot.sound), no `sorry` and no `native_decide`. Included are (P-price) for all 114 patterns and all excluded labels, and (H) for every real star. The files are in `Priced2/`; the theorem is `priced_bound2` in `FinalQ.lean`. The budgets for pairs that are not clean are asked for only for j ≥ 1, as in section 4: at j = 0 one of them fails for these weights. The hand part is proved again there without the condition c0 ≥ 0, which the first set of weights has and the second has not.
- **Theorem 51.1(b), the first step** (folder `Priced/`). Under the same conditions |d| ≤ (1/6 − 32347/2100000000)V². Here d is the signed count of tetrahedra over a general direction. All steps are included: the price formula, the counts, the charges, (P-price) for all 149 patterns and all excluded labels, and (H) for every real star. The finite parts are computed by the Lean kernel; no solver and no other program is trusted. It uses Lean's three standard axioms (propext, Classical.choice, Quot.sound), no `sorry` and no `native_decide`.
- **Theorem 51.4**, V ≥ 6, under the same conditions, with 1/6 − 2.2·10⁻¹⁴ as the main form and 1/6 − 4·10⁻¹² from Lean's own count.

Differences from the paper proof of 51.1: Lean proves (H) for real stars only, which is what the theorem needs, not for every abstract labelled tree; it shows only that the total is ≥ 0, not the least total; the price formula goes by induction on the number of corners; Lemma 5 is proved by counting surface tetrahedra. For the excluded labels Lean uses the table of the earlier theorem, 684 of 2,200 coded types. The text of the proof as the readers had it describes a table with 480 excluded types. Every exclusion that Lean uses is proved there to cost at least 3 units, so this is a difference of lists and not a gap.

**On paper only:** the small movement of special corners and maps to general position; that the signed count is the topological degree; the passage from systems of equations to vertex maps (Bihan); Theorems 51.2 and 51.3; for Theorem 51.1 also the least totals of (H), and for (a) the statement that all 114 patterns are needed. All 91 files of `Priced2/` passed a second run through the Lean kernel (`leanchecker`).

## 9. What is quoted

- **Perles** (unpublished), for the picture at a corner when all edges are present (Lemma 1: no inner edges, a stacked 2-sphere). It appears with A. Altshuler and L. Steinberg, 1973 (doi 10.1016/0097-3165(73)90074-5; not read in full); B. Bagchi and B. Datta, 2013 (doi 10.1112/s0025579313000016), prove it in every even dimension; I. Novik and H. Zheng, 2025 (arXiv 2505.20699), Lemma 4.1, give a short version. A short proof is in 3.1.
- **F. Bihan**, arXiv 2610.29808, Lemma 3.1 with Theorem A: the passage from systems of equations to vertex maps. It is needed only for the meaning of the result for equations.
- Standard facts: Euler's formula, Radon's theorem, the three-term relations of determinants, the planarity of the graph of a 2-sphere and K₃,₃, Helly's property of subtrees.

## 10. Credit

- The question is Frédéric Bihan's (arXiv 2610.29808 and 2611.34336).
- The counts A_j, their independence of u, the symmetry A_j = A_(4−j) and the relation Σ_v d_v = 4d + A₁ (Step 1 of Lemma 3, used again in section 6) are not ours: they are equation (3.1) and Corollary 3.2 of A. Hattori and M. Masuda, *Theory of multi-fans*, Osaka J. Math. 40 (2003), 1–68, arXiv math/0106229, in the case of the multi-fan given by the vertex map. The proof here is written for this setting.
- The structure of the hole at a corner when all edges are present: Perles, Altshuler and Steinberg, Bagchi and Datta, Novik and Zheng (section 9).
- Lists of all shapes with every two corners joined and 10 or 11 corners, used for tests: M. Firsching (doi 10.1007/s10107-017-1120-0), who uses lists of H. Miyata and A. Padrol (doi 10.1080/10586458.2015.1015084).
- Lemma 11 is close to known facts: every such shape with seven corners is cyclic (B. Grünbaum), and shapes with all edges present in even dimension are rigid (I. Shemer, 1982). We believe both facts are known; the sources have not been opened.
- Many edges in exactly three tetrahedra, order n^(3/2) in convex shapes and order n² in spheres that are not convex: E. Nevo, F. Santos and S. Wilson (doi 10.1007/s00208-015-1232-x). Theorem 51.2 is about the constant for shapes with all edges present.

## 11. Literature

We found no earlier source for the bound 1/6 or for a bound below 1/6, and none for an upper bound on the number of edges in exactly three tetrahedra when all edges are present. Searched on 2026-12-24: alphaXiv, SciSpace, OpenAlex (in part), the web and Crossref; on 2026-12-25 again, shortly: the web, alphaXiv and Consensus for bounds on the degree, the web and OpenAlex for edges in exactly three tetrahedra. Hits were read by title. **MathSciNet, zbMATH, Google Scholar and X were not searched**, and arXiv was not searched directly. For the price formula (Lemma 3) and for Theorem 51.3 no literature search has been made. "Not found" proves nothing.

## 12. What is not claimed

- No constant below 1/6 for all shapes. Theorems 51.1 to 51.4 are stated and proved only when all edges are present; section 12.1 says what follows when very few pairs are missing. The best bound for all shapes stays 1/6.
- No proof of 1/8 for any class of shapes.
- No claim that the constants are close to the truth.
- The solver answers for Theorem 51.1(a) on paper have no stored proof certificates; the Lean proof does not use them.
- Theorem 51.2 is not below V²/6, so it does not by itself give a constant below 1/6.
- Tests on real shapes say little about the patterns: in real shapes with few corners only 8 of the patterns occurred with all border triangles clean, all with 5 or 6 ring corners.

### 12.1 Missing edges are open: what is known about the method there

Let M be the number of pairs of corners that are not joined, and let I be the sum over all corners v of the number of edges of the hull of the other corners that are not edges of the shape. Always I ≤ 3M for V ≥ 7. The first three points were checked by one reader (B403); who checked the fourth is said there; the fifth is one line from a bound that is checked in Lean.

- **A missing pair pays a price (proved).** The exact count behind Lemma 3 reads for all shapes 2V² − 12d = 7V + M + (3M − I) + (5/2)q + 3D + Σ def (Addendum 50, section 4). Let V ≥ 7. Taking corners away in random order gives 2D ≥ V − 3 − M + Σ π(L), summed over the even pairs. (By Theorem 8 of Addendum 50 a step from s to s − 1 corners adds 1 + (even − I)/s to 2D. With m_s the average number of missing edges at s corners, the average of I/s is ((s − 2)/s)·m_s − m_(s−1). Summed over s = 6, …, V this is at most m_V − m_5 = M. The five corners at the start give 2 + [even].) If one uses only half of the term 3D, this gives

  2V² − 12d ≥ (31/4)V − 9/4 + M/4 + (3M − I) + (5/2)q + Σ def + (3/4)·Σ π(L).

  So every missing pair pays at least 1/4, but the prices of the even pairs (Σ π) are halved. The prices of negative tetrahedra, (5/2)q, and of def stay as they are.
- **Bounded terms (proved).** The number of hole pairs is V(V − 4) − 2M + I, and the counts of the marks z and j change by at most a fixed multiple of M + I + q.
- **Terms that are not bounded by M.** There are real shapes with M = V/3 missing pairs and about V²/3 stars that have both ends of a missing pair among their corners. In the same shapes a single extra edge at a corner lies in V − 3 hole tetrahedra. (Built for V = 9, 12 and 15.)
- **Few missing pairs (a short consequence of Theorem 51.1(a); found by reader B547, derived again by B560 and, in this form, by B562).** Let t corners be enough to meet every missing pair, V − t ≥ 7. Take these t corners away one after the other. An edge between two corners that stay remains an edge, so the shape that is left at the end has all edges present. When a corner v is taken away, the surface before minus the surface after is, as a signed sum, the sum of the borders of the simplices v + T, where T runs over the hole tetrahedra at v (as in Step 3 of Lemma 3; this part of the step does not use that all edges are present), and the degree on the border of one simplex is −1, 0 or 1. So the degree changes by at most the number of hole tetrahedra at v. That number is at most V − 4 + i_v, where i_v is the number of pairs that are an edge without v but not with v (Addendum 50, section 2.1, formula (2)). Each such pair was missing before and is joined afterwards, so all i_v together are at most M ≤ tV. Hence |d| ≤ (1/6 − 3.11·10⁻⁵)(V − t)² + t(V − 4) + M ≤ (1/6 − 3.11·10⁻⁵)V² + 2tV. This is below V²/6 by a fixed share of V² when t is less than about 1.5·10⁻⁵·V, in particular for any fixed number of missing pairs and V large.
- **Many missing pairs.** If M ≥ cV², then |d| ≤ (1/6 − c/12)V² by 12|d| ≤ 2V² − 7V − M (Addendum 50, section 3).
- **Open.** Everything between: shapes with fewer than order V² missing pairs that cannot be met by a very small share of the corners. There we do not know whether the losses from the terms above stay below the gain, and we have no constant below 1/6. So there is none for all shapes.

## 13. Checks and files

*Codes.* B with a number is the name of a reader (a fresh session of Claude that did not write what it read).

*Letters.* On 26 December the letters of Theorem 51.1 were exchanged, so that the better bound, now checked in Lean, comes first. Reports written before (B541, B547, B560) call it 51.1(b).

*Reading of this text.* Reader B541 compared this write-up with its source pages and derived the parts again that nobody had read before. No theorem fell. The repairs are worked in; the repaired sentences and their proofs were then read by one more fresh reader (B560: no theorem fell); the small repairs of that reading, and lines on later Lean checks, have been read again only by the session that put them in. B561 read every place where the letters (a) and (b) occur. B562 then read the shorter version of this text that was published first on 26 December (commit a077a61 of this repository); its repairs are worked in here too. B547 read section 12.1 (tested on 8,238 random shapes with 6 to 10 corners).

**Readers** (all Claude, none wrote what it read).

| part | who | what was done again |
|---|---|---|
| 51.1, sections 3 and 4 by hand | B400 | all lemmas; repairs worked in |
| 51.1(b), whole chain | B402 | all steps derived again; own programs for (P-price) 149 of 149 (two solvers), for the labels, for (H) and for the budgets; about 55 million star evaluations on real shapes with 7 to 11 corners, none with G < 0 |
| 51.1(b), second set of programs | B401 | (P-price) and (H), written from the text |
| 51.1(a), whole chain | B403 | own programs written from the text alone: 114 of 114 patterns (two solvers), labels, budgets, (H). Found that the case j = 0 must be excluded in words. Not checked by it: the first identity in the proof of Lemma 3 (tested on numbers only) |
| 51.1(a), the programs of B401 and B402 | run unchanged by the author's side | 114 of 114; same least total |
| Lean statement of 51.1(b) | B363 (at a stage where (P-price) and (H) were still assumptions), B364 (final state) | statement and hypotheses compared with the text; by B364 also all 149 patterns and all weights; second kernel check of six files by B364 |
| 51.2, count and bound | B190 | derived again; exact on all test data |
| 51.2, rule R2 | B191 | every line derived again; the last case and the table of 36 cases with its own program; more than 2 million exact tests on real shapes without failure |
| 51.3 | B214, B434 | mathematics; the numbers 1/3600 and 1/600 are B434's and were read by B437 |
| 51.3, computer part | B203 (author), B215, B434 | 44 words of degree 5, 7 to 12 and the degrees 4 and 6; proof files checked with drat-trim for the first two programs |
| Lean statement of 51.1(a) | B366 | statement, all 15 weights and all 114 patterns compared with the text by its own program; own count of the budgets; axioms printed again. It did not compile the generated files again |
| 51.4 | B221, B222 (whole chain), B224 (final text alone), B223 (sign rules); Lean statement: B360 | three separately written programs for the 134 patterns, three for step 3 |

No solver answer for 51.1 on paper comes with a DRAT proof file. In Lean the refutations for 51.1(b) and 51.1(a) are checked step by step by the kernel.

*Done while this text was written* (exact numbers): the budgets, side conditions and k = 4 for both certificates; the finite steps of rule R2 (91 extensions, 2,981,160 pairs, 0 left; the 36 cases); the count of the 54 words ([code/count_words.py](code/count_words.py)); and, on 230 random shapes with 6 to 10 corners and all edges present, Lemma 3, the counts of Lemma 2, the number of tetrahedra, corners and gluings of W in Lemma 4, the count (5.1) and Theorem 51.2, without a failure ([code/check_identities.py](code/check_identities.py)). The proof of Lemma 4(iii), (iv) and the bounds in Step 1 of section 6 are written here in a shorter form than in the texts the readers had.

**Files.**
- `data/CERT1-patterns.txt`, `data/CERT1-weights.json`, `data/CERT2-patterns.txt`, `data/CERT2-weights.json`: patterns and weights of both certificates. `data/CERT2-outputs/`: outputs of the checks of the second one.
- `code/check_budgets.py`, `code/check_R2.py`, `code/count_words.py`, `code/check_identities.py`: small programs written with this text.
- `code/priced-rules/`: the author's programs for section 4 (search for patterns and weights, and checks). The programs that were written separately for checking are those of B401, B402 and B403 in the readers' folder.
- `theorem-51.4/`: the full text of the earlier theorem (`PROOF.md`), the 134 patterns (`patterns.pat`) and the programs. One file of tables, `table2.txt`, is included.
- Lean: [../lean-n4-all-shapes/](../lean-n4-all-shapes/README.md), folder `Priced2/` for the main result, Theorem 51.1(a), `Priced/` for Theorem 51.1(b) and `BelowSixth/` for Theorem 51.4. Checksums of these files: `LEAN-FILES.sha256` (check with `sha256sum -c LEAN-FILES.sha256` in this folder).
- Readers: [../reviews-addenda-50-55/](../reviews-addenda-50-55/README.md).
- `SHA256SUMS`.

Not included because of their size: two large intermediate tables of B402 (7 MB; the programs in the readers' folder write them again) and the proof files of the sign solvers for Theorem 51.3.
