# REPORT S22: cold review of S16/REPORT.md (grid pattern G_m by 2-faces of convex 4-polytopes), 2026-12-24
Own code only: gridcheck.py (exact integer checker), control.py, fam3.py (3 x m numbers and instances). I wrote none of S16's work.

## Verdicts
| item | verdict |
|---|---|
| 6x6 realised, both certificates (g6x6_1000, g6x6_b) | CORRECT, EXACT (own checker, two independent face tests) |
| 4x8, 5x6 certificates | CORRECT, EXACT |
| label renaming "a_x = a_(-x), c_(-k) = c_k" gives exactly the grid | CORRECT (checked, not just read) |
| 3 x m family for all m (section 3) | CORRECT after one small repair (m = 1); all numbers recomputed exactly |
| Descartes/Laguerre rule as used | CORRECT statement; reference: see below (S16's "Problem 77" not confirmed) |
| consequences 2 x m, m x 2, m x 3 | CORRECT (deletion; G_{K,M} and G_{M,K} are the same pattern after a_i -> a_(-i)) |
| "nothing about (LOW*) or c*" (section 5) | CORRECT |
| t* >= 7 in S7's notation | CORRECT |
Not checked by me: 4x7 (pool/), 5x5 records, float tables, search programs, section 6 (sign solver).

## 1. Certificates (own exact checker gridcheck.py)
The checker builds G_{K,M} itself (corners a_i, 1-M <= i <= K-1, b_j, c_k; t(j,k) = a_(j-k) b_j c_k), maps file labels by S16's
renaming and compares: renamed label set = corner set, file triangle list = the K*M grid triangles (as sets), every pair of corners
in at most one triangle (so two triangles share at most one corner). All face tests are run on MY grid list, not on the file's.
Face tests: (A) the given functionals (0 on the 3 corners, > 0 on the other vectors); (B) LP-free, from the points alone: in the
2-dim quotient R^5/span(T) the images lie in an open half-plane iff some x has det(T,x,y) of one sign for all y != x (valid since no
det vanishes); (C) enumeration of all facets (4-sets with all other vectors strictly on one side), grid triangle in some facet.
| file | pts | h > 0 | 5x5 dets (zero) | (A) | (B) | (C) | f-vector (V,E,T,F) |
|---|---|---|---|---|---|---|---|
| g6x6_1000 | 23 | yes | 33649 (0) | 36/36 | 36/36 | 36/36 | (23,133,220,110) |
| g6x6_b | 23 | yes | 33649 (0) | 36/36 | 36/36 | 36/36 | (23,139,232,116) |
| g4x8 | 23 | yes | 33649 (0) | 32/32 | 32/32 | 32/32 | (23,126,206,103) |
| g5x6 | 21 | yes | 20349 (0) | 30/30 | 30/30 | 30/30 | (21,127,212,106) |
Euler V-E+T-F = 0 and 2T = 4F in all four; all points are vertices; all pairs of vectors independent (distinct points).
Controls: on all 1771 triples, test (B) gives exactly the 220 (resp. 232) triangles of the facet complex. Moving a0 (last coordinate
0 -> 400) leaves 23/36 faces and 20/36 valid functionals, so the tests do fail when they should. The two 6x6 solutions are
combinatorially different (110 vs 116 facets). sha256 of g6x6_1000.txt = 36cb6982..., as S16 says.
Wording repair: "coordinates <= 1000 after the half-space chart" should read "integer vectors in R^5 with entries of absolute
value <= 1000" (the chart points p/(h.p) are not integers).
**Edge degrees (facets at an edge = triangles at it; the polytopes are simplicial).** g6x6_1000: 108 grid edges, degrees
{3:28, 4:26, 5:22, 6:16, 7:6, 8:6, 9:2, 10:2}; largest edge degree of a grid triangle {4:2, 5:8, 6:10, 7:6, 8:6, 9:2, 10:2}.
g6x6_b: {3:18, 4:38, 5:24, 6:4, 7:10, 8:4, 9:6, 10:4}; per triangle {4:4, 5:6, 6:4, 7:10, 8:2, 9:6, 10:4}. Not neighbourly (133 resp.
139 of 253 pairs are edges). So all 36 triangles lie in T_11; only 2 (resp. 4) lie in T_5.
**Definitions on the pages.** START-HERE section 3: L(n) = largest number of triangles that are 2-dimensional faces of the convex hull
of n points in 4-space, no two of them sharing an edge; (LOW*): L(n) grows more slowly than n^2. P652 Theorem A: (LOW*) is equivalent
to the version with low triangles T_D, and needs no degrees (remark (ii): general position, edge-disjoint 2-faces). So lowness plays
no role in (LOW*) as stated, and S16's triangles count: they are 2-faces and pairwise share at most one corner. Hence (EXACT)
L(21) >= 30 (5x6), L(23) >= 36 (6x6; 4x8 gives 32), L(2m+5) >= 3m for all m (3 x m). Compare n^2/6 = 88.2 at n = 23.

## 2. The 3 x m family (section 3), checked by hand; all numbers recomputed (fam3.py, Fractions)
- Values of y_(j,k) = y_j G^(-k): at e_j' it is y_j,j' L_j'^(-k); at c_k' it is f_j(k'-k); at a_i it is q_j(i-j+k) with
  f_j(t) = sum_l y_jl g_l L_l^t, q_j(t) = sum_l y_jl h_l L_l^(-j) L_l^(-t). Re-derived: CORRECT. The corner a_(j-k) gives t = 0: CORRECT.
- First three entries of y_1, y_2, y_3: (0,36,35), (12,0,1), (116,5,0): zero exactly at j, positive elsewhere. CORRECT.
- Six sums, coefficients by increasing base (zeros dropped): f_1 (1,5,8,10): 80,-144,-6,70; f_2 (1,2,8,10): 28,-36,6,2;
  f_3 (1,2,5,8): 168,-348,-20,200; q_1 (1/10,1/8,1/5,1): 700,-240,-540,80; q_2 (1/10,1/8,1/2,1): 2,30,-60,28; q_3 (1/8,1/5,1/2,1): 125,-3,-290,168.
  Each has exactly 2 sign changes (+--+, +-++, +--+, +--+, ++-+, +--+). Bases distinct and positive. CORRECT.
  S16's phrase "pattern + ... - ... +" is right in the sense "+ block, - block, + block".
- Values: all six vanish at 0; (f(1), f(-1)) = (12, 1149/20), (24, 219/20), (972, 15); (q(1), q(-1)) = (12, 2460), (39/20, 168), (1521/40, 573). CORRECT.
- Rule (Laguerre's extension of Descartes): for F(t) = sum alpha_l e^(mu_l t), mu_l distinct real, the number of real zeros counted with
  multiplicity is at most the number of sign changes of the alpha's ordered by mu. Put mu_l = ln(base). Reference confirmed by web search:
  G.J.O. Jameson, "Counting zeros of generalised polynomials: Descartes' rule of signs and Laguerre's extensions", Math. Gazette 90 (2006)
  223-234, Theorem 3.1; original: E. Laguerre, J. Math. Pures Appl. (3) 9 (1883) 3-47. Polya-Szego, Aufgaben und Lehrsaetze II, Part V,
  Chapter 1 contains Laguerre's results (as Jameson states); the problem number 77 I could NOT confirm: cite Jameson Thm 3.1, or give the
  proof: induction on the sign changes S; at a change between mu_r and mu_(r+1) pick mu* in between, G = e^(-mu* t) F has the same zeros,
  G' has coefficients alpha_l (mu_l - mu*) with S - 1 changes, and Rolle gives Z(G) <= Z(G') + 1.
- No zero with |t| >= 1: at most 2 zeros; 0 is one. Double: no other. Simple: F changes sign at 0, F(+-1) > 0, so the second zero is
  in (-1,0) or (0,1). Either way none in |t| >= 1 and F > 0 there (continuity from F(+-1) > 0). CORRECT. (Float: F'(0) != 0 in all six,
  so the simple case occurs.)
- Half-space: REPAIR NEEDED for m = 1 only. "Each vector is off some triangle" fails for m = 1: c_1 lies on all three triangles, and
  my exact run shows the sum of the functionals is 0 at c_1. For m >= 2 it holds (b_j off other rows; c_k off column k' != k;
  a_i lies in at most 3 of 3m triangles). Repaired text: "For m >= 2 ... ; the case m = 1 follows from m = 2 by deleting corners."
- Non-collinear: G^(-k) maps the corners to multiples of e_j, g, G^(-j)h; ranks 3, 3, 3 (exact). CORRECT.
- Distinct points: if u != v gave the same point, one of them lies on a triangle avoiding the other (two triangles share <= 1 corner,
  and b's, c's lie on >= 2 triangles for m >= 2), whose functional would be 0 and > 0 at the same ray. CORRECT (S16's sentence is terse).
- Exposed 2-face, all points vertices: CORRECT.
- General position after a small move: CORRECT (finitely many strict inequalities; the 2-dim annihilator of three independent vectors
  moves continuously, so y_t can be re-chosen nearby; nonzero determinants are a dense open condition). Not needed for L(n) anyway.
  Own instances m = 2, 3, 4, 8, 12 (integral rescalings): all 3m faces by tests (A), (B), (C); all 5x5 dets nonzero (m = 12: 118755),
  i.e. already in general position, as S16 says for 3x4, 3x8, 3x12.

## 3. What follows
- S7 Prop. (a): if G_t is realisable for EVERY t, then L(4t-1) >= t^2, so with L(n+1) >= L(n) (P659) L(n) >= c n^2 and (LOW*) is false.
  (b): if G_t fails for ONE t, no S of density delta in [m]^2 is realisable for m >= m0(delta,t) (multidimensional Szemeredi: S contains
  {(j0+da, k0+db)}, which after relabelling a'_e = a_(j0-k0+de) is G_t; delete the other corners). I re-derived the relabelling: CORRECT.
  (c) t* = least t with G_t not realisable (infinity if none), in {6,7,...}. 6x6 realised gives t* >= 7: CORRECT.
- (LOW*): NO bearing. 6x6, 4x8, 5x6 are single finite configurations; the 3 x m family is linear (3m faces on 2m+5 points), below the
  known n log n (P659) and n^(3/2) (START-HERE) lower bounds asymptotically. Only "G_t for all t" would refute (LOW*).
- (2C), (3C): NO bearing. Both are o(n^2) statements (P669, P672, LEDGER line 15); finite examples and linear families decide nothing.
  (A realisation of G_t for all t would refute (LOW*) and hence (2C) by P672; whether it would refute (3C) needs the three classes
  clustered near three independent directions, which S16's points are not; not examined.)
- c*: NO bearing; 1/8 <= c* <= 1/6 unchanged.
- How it may be worded: "The 6x6 grid pattern (36 pairwise edge-disjoint triangles on 23 points) is realised by 2-faces of a simplicial
  convex 4-polytope (exact integer certificate, checked by two independent programs); the 3 x m pattern for all m by an explicit family.
  This removes the suspected obstruction at 6x6; it does not decide (LOW*)."
