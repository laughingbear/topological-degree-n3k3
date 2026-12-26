# REPORT B184 - is c* <= 1/6 proved?
## 1. Result for a non-mathematician
The claim is **CORRECT**. No step fails and no repair is needed; a few reasons that the text leaves out are supplied below.
The surface of a convex 4-dimensional shape with V corners can wrap at most (2V^2-7V)/12 times around the 3-sphere.
So the best constant lies between 1/8 and 1/6 (the old upper limit was 3/16). I derived every step again by hand.
My own exact program checked it on 3000 shapes and 56,726 maps without one failure.
## 2. Checkpoint
Passed. Verdict: correct. This is one review by one reader.
## 3. Statements and status
- A. |d| <= (2V^2-7V)/12 for every simplicial 4-polytope and generic map: claim's proof, derived again, CORRECT.
- B. w_v = (m_v-2-q_v)/2+(N1(v)-N3(v))/2 and 4d = F-2q+(N1-N3)/2-X+Y: derived again, and EXACT in tests.
- C. For V >= 7 a missing edge is inner for at most 3 corners, so |d| <= (E+3V(V-1)/2-5V)/12. PROVED (own, UNREVIEWED). The constant stays 1/6, because for shapes with all edges i_v = 0 anyway.
- D. For d >= 0: 8d <= 2F+2*E3-2V+2*sum(i_v)+q, E3 = number of edges lying in exactly 3 tetrahedra. PROVED (own, UNREVIEWED).
  For shapes with all edges and same-sign maps: 4d <= F+E3-V, so d <= V^2/8+E3/4.
- E. The one-corner bound w_v <= (p_v+i_v-1)/3 is sharp for suitable links with m_v = 3k+1. PROVED (own, UNREVIEWED). The links in the proof are abstract (link plus vectors); I did not show that each one occurs in a convex shape. In the random tests the bound was reached with w_v >= 2 on real shapes in 4,873 maps. So a better constant probably has to compare different corners.
## 4. Proof check, step by step (all derived again)
**Quoted identity.** For u = sum c_k C_k in a tetrahedron t, the number of corners v of t with all other coefficients positive is 4 (all positive), 1 (exactly one negative) or 0. Summed with signs over t: sum w_v = 4d+X-Y, for every single generic direction u.
The orthants with three negative coefficients are the antipodes of those with one, so the share D_t < 1/2 and Y <= q/2 (exact form: Y(u)+Y(-u) <= q).
**Step 1.** Corners of a simplicial polytope can be moved slightly into general position without changing K. The tetrahedra of conv(P-v) seen from v form a ball bounded by Lk(v).
No corner u becomes inner: if v sees every tetrahedron of conv(P-v) at u, then u is inside P, but u is a corner of P. No other corner disappears either.
Euler: t = m-3+i, r = m-4+2i. V = 5 is trivial (d <= 1); V = 6 works directly.
**Step 2.** K and the surface of conv(P-v) agree outside the hole, so N_v and the star of v have the same oriented boundary. A boundary triangle abc has sign det(C_v,C_a,C_b,C_c) times orientation, which is the sign of the tetrahedron vabc. So w_v is the same number, with the same sign, as in n4-bounds.md.
If the origin has barycentric coordinates l_i in the image of T, triangle i has sign(l_i) times the orientation of T. The l_i sum to 1, so "all 4 positive" means inside with +, "none" means inside with -.
c <= (a-1)/3 holds for a = 0..4. If C_v is dependent with an inner triangle, move the vectors slightly; d and all signs in K stay.
**Step 3.** Inner edges are not edges of K: an edge ab of K lies in at least 3 tetrahedra, at most 2 of them contain any third corner v, so one survives next to the hole and ab is on the boundary.
If ab is missing, project along ab to R^3. The image point o of ab lies in the hull of the other images, hence of at most 4 of them. The line ab then meets their simplex, and it meets it inside the segment, otherwise a or b would not be a corner. Removing a corner outside these 4 keeps ab missing.
**Step 4.** (4p+4(V(V-1)/2-E)-V)/3+q/2 <= (2V^2-7V)/3 is right. For d < 0 reflect one coordinate of the vectors: p and q swap, d changes sign, and the bound does not use the sign of d.
**Where convexity is used.** (i) N_v exists: a filling of the link without inner corners whose inner edges are not edges of K. (ii) sum i_v <= 4*(missing edges). Everything else works on every closed oriented 3-manifold.
For a general 3-sphere the link can still be filled, but i_v may be about m_v, and then the bound is useless. So the proof does not cover arbitrary spheres or manifolds; no conflict with 0.137, which is below 1/6 in any case.
**Proof of C.** Let o be inside the simplex of s1..s4 in R^3 and x a fifth projected corner. -x lies in the cone of three of the s_i, say all but s_j. Then o is in the hull of x and those three, so s_j is not needed.
**Proof of D.** A T with a = 1 has three non-positive triangles. Either one of them is a boundary triangle under a negative tetrahedron (at most q_v such T), or all three are inner.
Let n_k = number of T with k inner triangles. Sum (k-2)n_k = 2r-2t = 2i-2, so n3+2n4 = n1+2n0+2i-2. A T with one inner triangle has a corner of degree 3 in Lk(v), different for different T; if t = 1 there are four such corners.
So N1(v) <= (degree-3 corners of Lk(v))+2i_v-2+q_v. Sum over v and put into B with Y <= q/2.
**Proof of E.** Start with one T with a = 4. Repeatedly glue to a positive boundary triangle a T with a = 1 (its new corner can be put in any sign region), then a T with a = 4 on each of its two other negative triangles (new corner opposite the triangle's cone). Each round adds 3 corners and 2 to w_v, all boundary triangles stay positive: w = (2m-5)/3 = (p_v-1)/3.
**Program (EXACT, own, 128-bit whole numbers; claim/route-3-code not used).** own/check_all.cpp.
It checks K closed, the boundary of N_v = Lk(v) with orientation, no inner corner, Euler counts, w_v from its definition against N4-N0, identity B at each corner and in total, the w_v bound, sum i_v <= 4*(missing edges), statement C, 4d = sum w_v-X+Y at an exact direction and its antipode, Y(u)+Y(-u) <= q, and the final bound.
| V | shapes | with all edges | largest d | smallest d | bound |
|---|---|---|---|---|---|
| 6 | 636 | 470 | 1 | -1 | 2.5 |
| 7 | 581 | 225 | 3 | -3 | 4.08 |
| 8 | 576 | 152 | 4 | -4 | 6 |
| 9 | 603 | 114 | 6 | -6 | 8.25 |
| 10 | 604 | 120 | 6 | -6 | 10.83 |
Mixed signs in 53,326 of 56,726 maps. "At most 4 corners" occurs only at V = 6; from V = 7 on it is at most 3. Three planted errors (w_v bound made stricter, w_v with wrong sign, 3 replaced by 2) were all detected.
Statement D: own/check_e3.cpp, another 3000 shapes, 56,522 maps, no failure. No all-edges same-sign case with N1 > 0 occurred, so that special case rests on the proof alone.
**Cyclic example** (vectors rounded to 7 digits, then exact), odd V = 7..25: N0 = N1 = N3 = 0, N2 = V(V-5)/2, N4 = V(V-3)/2, X = (V-3)/2, q = 0.
The loss in c <= (a-1)/3 is 1/3 for every T with a = 2, in total V(V-5)/6 in sum w_v. That is the whole leading gap between 1/6 and 1/8.
**Run again:** cd own; g++ -O2 -o check_all check_all.cpp; ./check_all 2 3000 1500; ./check_all cyclic 25; same for check_e3 (3 3000 1500); python3 flat.py. Outputs: run-random.txt, run-cyclic.txt, run-e3.txt.
## 5. What does not work, and why
- 3 instead of 4 in step 3 does not lower the constant (statement C).
- For q = 0, "N1-N3 <= 2X+o(V^2)" is only a rewording of d <= F/4+o(V^2). It is not an easier statement.
- What would help: N1 <= a*V^2+o(V^2) gives c* <= (1+a)/8. The value a = 1/3 is 1/6; anything smaller is new. By D, for all-edges shapes and same-sign maps, E3 = o(V^2) would already give 1/8. The claimant's notes report at most 3V-16 such edges (V = 10..18), but that is a SEARCH and proves nothing.
- Warning on a heuristic in n4-bounds.md ("D_t near 0 means two nearly opposite pairs of corners"): this is not the only case. FLOAT (own/flat.py): a small flat square (largest angle 53 degrees, D = 0.0012) and four corners around a point (largest angle 109 degrees, volume 0.4997, D = 0.0005) also have D near 0. An argument using only opposite pairs is incomplete.
## 6. Next step
Record c* <= 1/6. Have C and D reviewed. Then bound N1, or E3 for all-edges shapes; for mixed signs the term q/8 in D must also be dealt with.
