# REPORT B437 (cold reader of B434, B435, B436 additions)

## A. Clean proof for (3)
**Setting.** k >= k0, V = 2k, labels in Z/2k; label 2j = p_j, label 2j+1 = q_j. h = 2 pi/k.
f(t) = (1, cos ht, sin ht, cos 2ht, sin 2ht). p_j = f(j). q_j = p_j with its complex coordinate r (r = 1, 2) multiplied by
exp(-a x^2 + c x^4 + i(s x - b x^3)), x = rh, (s,a,b,c) = (.2494, .0756, -.0135, -.0319).
**List L_k.** Take all {i,i+1,j,j+1} (4 different labels mod 2k). Remove the orbits under shift by 2 of
{-1,0,1,2},{0,1,2,3},{-3,-2,1,2},{-2,-1,2,3},{-1,0,2,3},{9,10,1,2},{11,12,2,3};
add those of {1,2,3,6},{-2,1,2,3},{-3,-1,1,2},{0,1,3,5},{1,2,-8,-6},{9,0,1,2},{10,0,1,2}.
(This is S(V,m), m = V-9, with every label raised by 1.)
**Theorem.** For all large k the points p_j, q_j are the corners of a simplicial 4-polytope with facet list exactly L_k; every two corners are
joined, and beta = 7.5 V.

**Step 1, exact formula.** Let D = d/dt. On the span W of the five coordinates of f, q_j = (exp(sD + aD^2 + bD^3 + cD^4) f)(j), because
D acts on e^{irht} as ix. On W, D^5 = -5h^2 D^3 - 4h^4 D, so the operator equals G_h(D) = sum_{m<=4} G_m(h) D^m, with G_m(h) -> G_m, the
Taylor coefficients of exp(sz+az^2+bz^3+cz^4). For p put G = 1. With S(x) = (2/h) sin(hx/2),
  det(f(t_1),...,f(t_5)) = C h^10 prod_{i<j} S(t_j - t_i),  C > 0 an absolute constant.
det is linear in each point, so for five labels with integer times t_i
  det(v_1..v_5) = C h^10 [prod_i G^(i)_h(D_i)] prod_{i<j} S(t_j - t_i), evaluated at the t_i.   (1)
**Step 2, limit.** Let k run through a sequence and take five labels for each k. After passing to a subsequence every cyclic distance of two
labels is constant or tends to infinity. "Bounded" is an equivalence relation; its classes are the clusters, with fixed relative positions.
Cut the circle in a gap that tends to infinity (or outside the cluster if there is only one) and lift to integers in cyclic order. A lift does
not matter, as v depends only on j mod k. Every cluster is then an interval block. For a pair from two clusters, 0 < t_j - t_i < k and
S(t_j - t_i) > 0; also |S'/S| = (h/2)|cot(hx/2)| <= 1/dist(x,kZ), S'' = -(h^2/4) S, so S^(m)/S -> 0 for each m >= 1.
In one cluster S(x) -> x with all derivatives, on bounded sets. Apply the Leibniz rule in (1) (at most 4 derivatives in each variable):
  det = C h^10 * prod_{pairs of different clusters} S * ( prod_clusters Delta(cluster) + o(1) ),   (2)
  Delta(l_1..l_r) = [prod G^(i)(D_i)] prod_{i<j}(t_j - t_i) = det( G^(i) t^m )_{i, 0<=m<r}.
Nothing is divided by a zero: p_j and q_j (equal times) are always in one cluster, where Delta is a polynomial. For q, t^m becomes, with
y = t+s and c' = c + a^2/2: 1, y, y^2+2a, y^3+6ay+6b, y^4+12ay^2+24by+24c'. **c' = -.02904232, not c.**
**Step 3, signs needed.** Delta of one label is 1. For T in L_k in cyclic order and another label l we need a sign e(T), not depending
on l, with e(T) det(T,l) > 0.
 (a) T in one cluster: e = sign Delta(T) != 0. l far: (2) gives Delta(T). l near: need e Delta(T,l) > 0 for every other integer l.
 (b) T = {i,i+1} u {j,j+1} with both gaps -> infinity: e = +1. Moving l past a pair is an even permutation. So the needed facts are
 Delta(A,A+1) > 0 and Delta(A,A+1,l) > 0 for A = 0,1 and all integers l != A,A+1. This covers l near one pair or far from both.
These are all cases: added tetrahedra have span <= 13. A cyclic one has a constant gap on one side (then read it from
that side; both parities of A are checked), or both gaps grow. l may have any distance. m = V-9 is span -9 across the seam.
**Step 4, the signs hold** (lim.py, own program, fractions, exact c'; second run with c' = -.0290 as in limproof.py). Delta computed by
differentiating Vandermonde products:
 - seven added tetrahedra: right for all integers l (values up to a Cauchy root bound, then leading sign);
 - {A,A+1,A+d,A+d+1}, A = 0,1, d = 2..13: right for all l exactly when not in the removed list (24 cases; the 7 failures are the 7 removed);
 - d >= 14, all l to the right, left, between: Delta > 0 (polynomials in two variables with coefficients >= 0 after substitution, and finitely
   many one-variable strips); the 4-label Delta > 0 too;
 - the pair facts of (b).
**Step 5, facets.** If infinitely many k had T in L_k and l with a wrong or zero sign, then (first coordinates being 1, a fixed sign means that
the plane through T supports) a subsequence as in Step 2 contradicts Step 4. So for k >= k0 every member of L_k is a facet of the hull,
and no further corner lies on its plane.
**Step 6, nothing else.** The full cyclic list has each triangle an even number of times. The removed and added orbits have equal boundary mod 2:
a condition on labels of span <= 14, so checking one k with no overlap (V = 60) settles all larger k. So each triangle of L_k lies in an even
number, hence (facets of a polytope) in exactly 2 members. L_k is closed under passing to a neighbour facet; the facets
of a polytope are connected through triangles, so L_k is all of them. Every label occurs in L_k, so all are corners.
**Step 7, degrees.** Edges {i,j} at cyclic distance > 14 lie in exactly the four facets {i-1,i or i,i+1} u {j-1,j or j,j+1}. Edges {i,i+1} have
degree V-4 or V-5. The other edges have bounded span, and their degrees do not depend on k. V = 60 gives per corner:
degree 3: 3, 5: 3, 7: 1/2, V-5: 1/2, V-4: 1/2, all others 4. So beta = 7.5 V and all pairs occur. QED (k0 not explicit.)

## B. Cheapest corner (4): PROVED for S(V,V-9), V large
Hole of corner v, label v = 0 (tetrahedra of P-v that have v beyond):
 - v = p: {-1,1,j,j+1} for all j except -10,-9,-4,...,3, and {-10,-9,-8,1},{-10,-8,-1,1},{-5,-4,-3,-1},{-2,-1,7,8},{1,2,9,10},{1,3,4,5};
 - v = q: {-1,1,j,j+1} for all j except -9,-8,-5,...,4,8, and {-9,-8,-7,-1},{-9,-7,-1,1},{-5,-4,-2,1},{-5,-2,-1,1},{-3,-2,1,2},{-2,-1,1,2},{-2,-1,2,3},{-1,1,2,5},{-1,2,4,5}.
Found by exact gift wrapping at V = 60 (56 = V-4 each). Limit signs (all l != v right, v on the other side) checked for all of them, all j, as
in Step 4; so by Step 2 they are facets of P-v for large k. With the facets of P that miss v they close up (checked V = 24..120, local, hence all
larger V). Degrees change only at bounded distance, so the cost is constant: **25 for p, 18 for q.** Not proved for m = 7 or other m.

## C. Item 1
- N_1+2N_0+2m_0 = 4r: derived (2m_2 = N_1+2N_2, F = m_0+3E3-m_2, F = V(V-3)/2), given N_3 = 0. N_3 = 0 for V >= 7 itself: not derived here.
- Bad edges: an N_0 edge spoils 9, an N_1 edge only 8 (one of the 9 has degree 3), an m_0 tetrahedron 6: at most 8N_1+9N_0+6m_0 <= **32r** <= 36r.
- psi <= 2/3 always, so n_bad(2/3+1/24) >= (E-E3)/24, n_bad >= (E-E3)/17 >= V^2/68. With 32r: r >= V^2/2176.
- 5n_4+4n_5+3n_6+2n_7+n_8 >= 6r+9V (exact identity with the terms of degree > 9). So 1/3600, 1/600 are right, and
  **1/2176 and 3/1088** follow in the same way (same finite check, same o(1)).
- Removal: D(P) = number of T with or_T sign det(C_T) prod sign lambda_i(u) = -1. Crossing the plane of C_a,C_b,C_c exchanges right and wrong between the two
  tetrahedra at abc, so D does not depend on u. Take u next to C_v: a tetrahedron v+t at v is wrong iff t is wrong in the 3-dimensional quotient, for the link of v.
  There the count is again independent of u, and u -> -u changes all three signs, so exactly half of the 2V-6 are wrong: V-3. The hole has V-4
  tetrahedra. So D(P)-D(P-v) >= 1. QED With missing edges: >= 1 - x_v, x_v = pairs that BECOME edges when v goes (not missing pairs at v).
  Hence D+M never grows under removal, M = number of missing pairs.

## D. Item 2
A. Visible facets all contain p. Facets of the new shape without x = old invisible facets. A new facet x+t without p: t is a horizon triangle, its visible
  facet is p+t. Conversely for visible p+t the facet beyond t does not contain p (its last corner is not p), so it is invisible and x+t is new. One-to-one. A
  facet whose images at time T are distinct never contains both x and p at a later step, so induction gives the Fact. Moments with 4 corners: the merge of
  two corners of the starting simplex leaves exactly 2 descendants (no limit normals needed in the wider class). Rest of s0 is counting only. CORRECT.
B. Facets with x: 2V-6; those without p correspond to the hole, V-4; so deg(px) = V-2. CORRECT.
C. If xvw is a triangle, vw loses 2 and gains the triangles at w in a (k(xv)-2)-triangle polygon: new degree <= k(vw)+min(k(xv),k(xw))-4; otherwise nothing changes.
  Longest edge inside S after t removals <= 2^t(L-4)+4 (L >= 4; L = 3 stays 3). cost sum - cost(S) = sum of m(m-1)/2 overlaps, each <= max(deg-3,1); sum of
  (m-1-t)2^t is 2^m-m-1. So the bound is (2^m-m-1)(L-4)+m(m-1)/2 for L >= 4, and m(m-1)/2 for L = 3, both <= (2^m-m-1)L. CORRECT, sharper.

## E. Tests, all exact
comb.py: S(V,m), V = 18..60, all odd m: closed, sphere links, all edges, 7.5V except m = V/2 (6V), V/2+1 (7.25V), V/2-1 (undefined).
real.py, big.py: realised (every facet against every corner) m = V-9, V = 22,24,26,28,30,32,36,40,50,60. Fixed parameters: V = 400, 600 all right; 100, 200, 300: 12, 6, 3 facet
orbits wrong. Formula (2): det/(h^10 prod S prod Delta) -> 1/4 on six cluster types up to V = 102400.
t12.py, V = 7..10, random vectors: D independent of u (11,917), removal (16,473 all-edge, minimum 1 reached; 84,543 missing-edge), degree rule 337,344,
sets of 3 2,994 (sharper bound reached), wider class 31,291, deg V-2 285: 0 failures. "x_v = missing pairs at v" fails 812 times. 44 words, psi max 2/3, next -1/24: reproduced.
