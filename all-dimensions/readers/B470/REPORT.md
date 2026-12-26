# Cold reading report, 2026-12-25
**Verdict: Theorems A, B, C and the Corollary are CORRECT. No gap in the logic and no counterexample. Four small wording repairs (R1-R4).**

| Item | Verdict |
|---|---|
| Tool 1 (w_e well defined, (1), S_m = S_(n-m)) | CORRECT AFTER REPAIR R1 |
| Tool 2 | CORRECT |
| A: g, mu, g(1), A; inequality (2) | CORRECT |
| A: n=3,4 and n>=5 endings, use of 2d <= p | CORRECT |
| A: G >= mu F (h_i >= 0) | CORRECT (quotes Dehn-Sommerville and h_i >= 0, known for all spheres) |
| A: table of factors, (3r-2)/(4(2r-1)) < 3/8, case n=5 | CORRECT |
| **Theorem A** | CORRECT (R1) |
| B: V = 6; Step 1, (W) | CORRECT |
| B: Step 2, walls and orientations | CORRECT (convexity used here) |
| B: Lemma 1 | CORRECT |
| B: Lemma 2 | CORRECT AFTER REPAIR R2 |
| B: Step 3, table, three identities, (H) | CORRECT |
| B: Step 4, N formula, I <= 5M | CORRECT (convexity used here) |
| B: Step 5 | CORRECT |
| **Theorem B**, limsup <= 5/16 | CORRECT |
| C: construction (orientation, wrap edge, convexity, V) | CORRECT |
| C: Step 1 (degree on K0) | CORRECT AFTER REPAIR R3, R4 (own proof below replaces the quotation) |
| C: Step 2 | CORRECT |
| C: Step 3 (sign, turning number, former subdivisions, both hubs) | CORRECT |
| C: Step 4, m=4n+1 | CORRECT |
| c5 non-decreasing | CORRECT |
| **Theorem C, Corollary** | CORRECT |

## Repairs
R1. (n >= 6 only, spheres that are not convex.) The link of a face in an arbitrary triangulated sphere need only be a homology sphere. The proof needs only that it is a closed coherently oriented cycle (each ridge in two facets), which is true. Also say that the image must miss 0, otherwise there is no degree; then "general position is no loss" is right.
R2. In Lemma 2 the common sign belongs to T (it depends on how T is ordered against g), not only to the quotient. It cancels: if sign(T,x_i) = sigma_T sign(D_i), all walls positive gives sum sign(D_i)[..] = sigma_T, times sigma_T = 1.
R3. The value (m-1)(m-3)/8 for n=0 is quoted from a paper I do not have. Self-contained proof: all facets are positive, so d = number of facet cones containing u. Take u = gamma(t), t generic, e_j = sign sin(t-y_j). Cramer and the sine formula: u is in the cone of (j,j+1,k,k+1) iff e_j = -1, e_(j+1) = +1, e_k = -1, e_(k+1) = +1. For 0 < t < pi/m the signs in cyclic order are +,+,-,+,-,...,+,-, with (m-1)/2 places (-,+), automatically disjoint. So d = binom((m-1)/2, 2) = (m-1)(m-3)/8.
R4. "The cone shrinks, so it does not contain u": add the reason. The limit vectors are independent, so the coefficients stay bounded and a limit point of them would put u in the cone of at most 3 vectors.

## Questions in the task
- Signs: c = 16 > 0. Facet (i-1,i',i'',i+1) -> (i',i'',i-1,i+1) is an even move, so the closing step has the claimed sign.
- Small V: V=6 gives 16|d| <= 16 (|d| <= 1); V=7 gives |d| <= 2. Nothing strict is claimed wrongly.
- h_i >= 0 is used only in G >= mu F (Theorem A), not in B.
- Convexity is used in B only for Q_v (step 2) and I <= 5M (step 4). (W) and Theorem A hold for every sphere.
- c5 monotone: the new vector strictly inside the cone of t replaces one cone by five that fill it with the same sign, degree unchanged.
- 1/7 is the best constant this family gives: with m+3n = V the maximum of m^2/8+mn+n^2 is at m = 4V/7, n = V/7.

## Derived again / only read
Derived again: every formula and step of A, B, C, including the n=0 degree. Used as known, not proved: Dehn-Sommerville, h_i >= 0, upper bound theorem, Gale's rule for cyclic polytopes, stellar subdivision keeps convexity (this one also checked exactly in 17 cases). Not checked: that Bihan's bound is |d| < F/2 (only its constant 1/2).

## Tests (own programs, exact integers/fractions for every sign; no failed assertion)
- testA.py: 4577 cases, n = 3..7, random convex shapes and random flip spheres (not chosen convex); (1), independence of u, S_m symmetry, Tool 2, (2), G >= mu F, final bound. The bound is attained for some n = 3 cases.
- testB.py: 1964 shapes (random 524, cyclic 538, near-joins 641, faces covered by new points 261), V = 7..13; every wall sign, Lemma 2 for 625135 pairs (v,g), N, the three identities, I <= 5M, (W), (H), final bound. I/M = 5 does occur.
- testC.py: 105 builds, 35 pairs (m,n), m = 5..13, random S; closed oriented surface, Euler number, V, each single jump of the degree, final degree at two u. 17 pairs with an exact convex realisation (every facet certified), V = 7 to 19.
- testD.py: Theorem B's identities on 6 convex shapes of Theorem C (V = 7,10,12,13,14,16) and the monotone step on the same 6.
Tests are evidence, not proof.

# Addendum (ADDENDUM.md, I-IV), 2026-12-25
| Item | Verdict |
|---|---|
| (I) exact form of Theorem B | CORRECT |
| (II) literal copy of the n=4 proof gives 7/20 | CORRECT (the quoted inequality is also proved: it is (2) of Theorem A for n=4, applied to the link of v) |
| (III) n^2 triangular faces, no common edge, V=4n-1 | CORRECT |
| (IV) small numbers of monomials | CORRECT AFTER REPAIR R5 (only k = 0, N = 6) |

(I) The combination n5-n4+n3-n2+n1-n0 differs from N by 2(n0+n2+n4). Sum of w over triangles = (10p-G-Lam)/2 gives the slack form of (W). (H)+4(W) as equalities gives 32d = N+11F-2q-2G-2(n0+n2+n4)-2Lam, which is the claim. The sign of d is not used.
(II) (2) for n=4 reads 4w <= 2p+(3/2)q-E/2 = 2F-E/2-q/2, for either sign of w. Sums 5F, 3G, 5q are right. 2x = S_4+S_1 >= -q. G = 2F+2V-4 gives 7F-3V+6; F ~ V^2 gives 7/20.
(III) The three squares are right. Zero set exactly a_i, b_j, c_(-i-j), independent. Dimension 6 already for n=2: the a, b, c vectors span e4, e5, e1-2e2, e1-2e3, e1, e4+e5+2e6. Sum of f_ij > 0 because i, j and i+j each take two values. Two shared corners fix (i,j). After a small move the function vanishing on the three moved corners and close to f_ij is still positive on the others, so the face stays.
(IV) R5: for k=0 the quoted rules do not literally apply (D(0,n) has no meaning). Say directly: N=6 is the surface of a simplex, |d| is 0 or 1 by Lemma 1, both occur, and the same for D(4,0). For k >= 1: D(5,1): 1; D(5,2): floor(5/2)+1 = 3; D(5,3)=D(3,5): floor(19/4) = 4; D(5,4)=D(4,5): 8. D(4,k)=D(k,4) in D(k,5)=D(5,k). Index shift N -> N-1 right.

Tests: testE.py: (I), (II) with exact signs on 627 shapes (d>0 191, d=0 226, d<0 210); (III) for n=2..6 exact: values, zero sets, rank 6, no common edge, and all n^2 triangles found in the exact convex hull after a move of size up to 1e-5. testF.py: climbing search (floats, end result confirmed exactly) found |d| = 1, 3, 4, 6 for V = 7, 8, 9, 10: agrees with 1, 3, 4 and stays below 8.
Correction to the first part: the smaller values listed from testB (2 at V=8, 3 at V=9, 3 at V=10) came from a weak search; use the ones here.
