# REPORT S31: cold review of S21 (6x7 certificate, Lemma R, Lemma P), 2026-12-24
I wrote none of S21's work. Own programs (folder S31): check67.py (exact checker, integers only), controls.py (controls, facet
enumeration), lpP.py and lpP2.py (FLOAT tests of Lemma P). Details and all numbers: NOTES.md.

## Verdicts
| item | verdict |
|---|---|
| (1) 6x7 certificate S21/cert/g6x7.txt | CORRECT, EXACT (own checker, three face tests agree) |
| (2) Lemma R | CORRECT after two one-line repairs (below); proof derived again |
| (3) Lemma P itself (G = diag(lam I3, mu, nu), distinct positive) | CORRECT; in fact stronger: <= 2 rows in the whole grid, and valid for finite K x M, M >= 2 |
| (3') "hence the shift ansatz gives at most 5 rows / never G_m for all m" | NOT PROVED as written: three spectral cases missing (below) |

## (1) Certificate (sha256 e64a5d96...8fdc as stated)
My checker builds G_(6,7) in the question's convention (corners a_i, b_j, c_k; t(j,k) = a_(j-k) b_j c_k; j = 1..6, k = 1..7, so
-6 <= i <= 5): 25 corners, 42 cells. Renaming into the file: a_i -> label a(-i), c_k -> label c(-k), b unchanged; injective.
- renamed corners = the 25 file labels; file triangles = the 42 cells (as sets); each of the 126 corner pairs in exactly 1 triangle;
- h.p > 0 on all 25 vectors; all 53130 5x5 determinants non-zero (Bareiss, cross-checked with Fraction elimination on 300 sets);
- (A) the given functionals: 0 on the 3 corners and > 0 on the other 22, for 42/42;
- (B) from the points alone: integer basis of the annihilator of the 3 corners (rank 2, so corners independent); the images of the
  other 22 vectors are non-zero and lie in an open half-plane (exact 2-dim test), 42/42. This is iff "exposed 2-face" given h.p > 0;
- (C) facet enumeration (4-sets with the other 21 vectors strictly on one side): f-vector (V,E,T,F) = (25,180,310,155), Euler 0,
  2T = 4F; all 42 grid triangles lie in facets; test (B) on all 2300 triples passes exactly the 310 facet triangles;
- all 25 labels are vertices (corners of faces; distinct rays by general position). Max |coordinate| = 100020, as stated.
- Controls: one coordinate +1 -> (A) 41/42; a0 := a1 + a2 -> dets 52899/53130, (A) and (B) 36/42; same file read as 7x6 in the
  same convention -> label/cell checks fail (7x6 is the same pattern only after a_i -> a_(-i), b <-> c). Run time 0.3 s / 1.7 s.
- Extra (not asked): facets per grid edge {3:35, 4:36, 5:18, 6:7, 7:10, 8:3, 9:5, 10:2, 11:2, 12:2, 13:4, 16:2}.
So: L(25) >= 42 (EXACT), and 6x6, 5x7, ... as sub-grids. Wording "|coord| <= 100020" refers to the integer vectors in R^5.

## (2) Lemma R (rev-symmetric realisation of an odd x odd grid: S is a reflection)
Derived again; steps central cell fixed pointwise (rev maps a_i -> a_(K-M-i)), fixed rays in Fix(S), dim Fix >= 3, averaging the
supporting functional y' = (y + S^T y)/2, y' = 0 on Fix(-S), contradiction if dim Fix = 3: all CORRECT. Two repairs:
R1. "sigma^2 = id gives S^2 p_v ~ p_v ... (after scaling) S^2 = I": S^2 is only diagonalisable with positive eigenvalues, not
    necessarily scalar. Repaired text: "Replace S by S' = S (S^2)^(-1/2) (positive square root of S^2, which commutes with S). Then
    S' p_v = lambda'_v p_(sigma v) with lambda'_v > 0 and S'^2 = I. The claim is about S'." (For the searches S = +-1 diagonal, S' = S.)
R2. The proof gives dim Fix >= 4, the claim says = 4. Add: "dim Fix(S') = 5 would mean S' = I, so p_v ~ p_(sigma v) and every
    vertex is fixed by rev; false unless the grid is 1x1."
Also needed and true: the p_v span R^5 (4-dimensional hull) and are distinct points. Lemma R concerns the symmetric search only.

## (3) Lemma P (shift ansatz)
Construction covered: one invertible linear G of R^5 with G b_j in R_{>0} b_j, c_k = G^k g, a_i = G^(-i) h, and the functional of
t(j,k) equal to y_j G^(-k) (one y_j per row); S16's 3 x m family is the case G = diag(2,5,10,1,8), b_j = e_j. Not covered: other
functionals, shifts by q > 1 columns, non-linear or two-parameter structures.
- b_j eigenvector: by the ansatz; eigenvalue > 0 is forced (value at b_j' is beta^(-k) y_j(b_j'), k = 1..M, M >= 2). CORRECT.
- 3-term lemma: Laguerre plus f(0) = 0, f(+-1) > 0 forces (+,-,+); convexity of f/b2^t gives f > 0 for all |t| >= 1 iff
  c3/c1 in W = (w0, w0 b3/b1); the same W for q. Recomputed, CORRECT. Only t, u = +-1 are used, so it holds for finite grids too.
- lam middle (kappa (mu/nu)^j in an open interval of ratio (nu/mu)^2) and lam outer (both orders; (1+w)/(1+z) and (1+1/z)/(1+1/w)
  range exactly over (mu/nu, nu/mu)): recomputed, CORRECT; <= 2 rows, adjacent.
- Stronger than stated: b_j in E is never used, so for this G the whole grid has <= 2 rows.
- FLOAT test (lpP.py, relaxed LP per row, b conditions dropped, j in -6..6, 300 random G): |t|,|u| <= 1: rows {0:237, 1:2, 2:61};
  <= 4: {0:244, 1:1, 2:55}; never 3, pairs always adjacent. Control with 5 distinct eigenvalues: up to 13 rows.
(3') The 5-row cap. Right in general: dim-1 eigenspace <= 1 row, dim 2 <= 2 (collinear vertices), dim 4 or 5 impossible
(S21 says "2 eigenvalues"; correct reason: minimal polynomial of degree <= 2, then all c_k lie in a 2-dim subspace, M >= 3).
The cap needs <= 3 rows in a 3-dim eigenspace E. GAP: Lemma P treats only the complement block diag(mu, nu), mu, nu > 0. Missing:
(a) complex pair, (b) a negative eigenvalue, (c) Jordan block mu I + N. S21's sentence on rotation blocks covers only (a) "extreme".
Own addition (a) for strips K x Z (all t), UNREVIEWED: modulus != lam: the oscillating term dominates at one end and is negative
infinitely often; modulus = lam: rational angle gives f(q) = f(0) = 0; irrational angle forces y_F antiparallel to g_F and
G^(-j) h_F parallel to g_F, so two rows would give a rotation by theta (j - j') fixing a direction: <= 1 row.
For finite grids (a) stays open: the relaxed LP (lpP2.py, rho = lam) admits 3 to 5 rows at |t| <= 4 and 3 rows at |t| <= 10.
(b), (c): FLOAT only, never more than 2 feasible rows (150 random each, |t| <= 4 and <= 10). Not proved.
Repaired wording: "Lemma P: if G = diag(lam I3, mu, nu) with lam, mu, nu distinct and positive, the ansatz has at most 2 rows
(any K x M, M >= 2). Consequently, if G is diagonalisable with positive real eigenvalues, the ansatz has at most 5 rows. For G with
a complex pair, a negative eigenvalue or a Jordan block beside a 3-dim eigenspace the cap is not proved (for strips K x Z the complex
case gives <= 1 row)." "It can never give G_m for all m" should be restricted the same way.

## Not checked
S21's searches (sections 3, 4, 6), Lemma R's numerics, the 7x7/7x8 runs, the "q > 1" GUESS, the third 6x6 float solution.
Nothing here bears on (LOW*) or c* (1/8 <= c* <= 1/6 unchanged); 6x7 is one more finite value L(25) >= 42.
