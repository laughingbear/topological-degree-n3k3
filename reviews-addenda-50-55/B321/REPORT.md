# B321 REPORT -- exact 4 x m family of helper h1

## VERDICT: CORRECT
The claim holds as stated: for every m >= 1 all 4m triangles t(j,k) = a_(j-k) b_j c_k are 2-faces, with the given
functionals y_j G^(-k). The intended proof (exponential sums + generalised Descartes rule) is valid; I wrote it out
below, with the one step the sketch leaves implicit (why "zero at 0, positive at +-1, <= 2 zeros" gives positivity at
all other integers). Every number checked exactly by my own code; independent exact face checker (no use of the y_j)
confirms m = 1..10, 16, 25, 40, 60. No repair needed. Only caveat: I could not look up Jameson (2006) Thm 3.1; the
rule is proved in full below, so the citation is not load-bearing.

## Proof
Notation: g = (g_0..g_4) = (2,3,4,9,11), G = diag(g), h = (1/12,2/3,1,17,9/2), c = (1,...,1), coordinates 0..4.
Points: a_i = G^(-i) h for i = 1-m..3, b_1..b_4 = e_0,e_3,e_4,e_1, c_k = G^k c for k = 1..m. f_(j,k) := y_j G^(-k).

1. Open half-space. All a_i, c_k have strictly positive coordinates and the b's are e_0,e_1,e_3,e_4, so
   (1,1,1,1,1) is > 0 on every vector.
2. Distinct rays. b's are distinct unit vectors, and differ from a's and c's (full support). c_k ~ c_l or
   a_i ~ a_i' would need G^d c ~ c or G^d h ~ h with d != 0: impossible, the g_r are distinct. a_i ~ c_l would need
   h_r g_r^(-s) constant in r (s = i+l); coordinates 0,1 give (3/2)^s = 8, no integer s.
3. Values at the b's. f_(j,k)(b_l) = y_j[row(l)] g_row(l)^(-k), sign = sign of y_j[row(l)], rows (0,3,4,1).
   y_1[0]=0, y_2[3]=0, y_3[4]=0, y_4[1]=0, and the other three entries in those rows are > 0 in every case
   (e.g. y_1: 11, 550, 3799). So f_(j,k) vanishes at b_j only and is > 0 at the other b's. (Coordinate 2,
   eigenvalue 4, carries all negative entries and is no b.)
4. Values at the c's. f_(j,k)(c_l) = sum_r y_j[r] g_r^(l-k) = P_j(l-k), P_j(x) := sum_r y_j[r] g_r^x.
   P_j(0) = sum of y_j = 0 for all j (exact). P_j(1), P_j(-1) = 106, 2048/9 | 38696, 679/2 | 1035, 574/3 |
   2432521336, 107988475, all > 0. Coefficient signs (bases increasing, zeros dropped): +,-,+,+ / +,+,-,+ /
   +,+,-,+ / +,-,+,+ : exactly 2 sign changes.
5. Values at the a's. f_(j,k)(a_i) = sum_r y_j[r] h_r g_r^(-(i+k)) = Q_j(i+k-j), with
   Q_j(t) := sum_r q_jr (1/g_r)^t, q_jr = y_j[r] h_r g_r^(-j). h > 0 so the q have the signs of y_j: 2 sign
   changes (order of bases reversed, count unchanged). Exactly: Q_j(0) = 0 for all j, and Q_j(1), Q_j(-1) > 0
   (approx 31.67, 834.7 | 70.60, 739.1 | 0.886, 52.71 | 878393.7, 1095322.2; tightest Q_3(1) ~ 0.886, exact > 0).
6. Rank 3. Applying G^(-k) (invertible, fixes the line of each b) maps {a_(j-k), b_j, c_k} to
   {G^(-j) h, b_j, c}; these 4 triples have rank 3 (nonzero 3x3 minor, exact). So each triangle spans a 3-space and
   its annihilator is 2-dim; f_(j,k) is a nonzero element (it is nonzero on b's).
7. Generalised Descartes (Laguerre). Let F(x) = sum_{r=1..N} a_r L_r^x, 0 < L_1 < ... < L_N, a_r != 0 real,
   V = number of sign changes of (a_1..a_N). Then F has at most V real zeros counted with multiplicity.
   Proof by induction on V. V = 0: all terms of one sign, no zero. V >= 1: pick p with a_p a_(p+1) < 0 and
   L_p < mu < L_(p+1). H(x) = mu^(-x) F(x) has the same zeros with multiplicities, and
   H'(x) = sum a_r ln(L_r/mu) (L_r/mu)^x has coefficients whose signs are flipped for r <= p and kept for r > p,
   so V(H') = V - 1 (the change at p,p+1 disappears, all others stay). By Rolle (with multiplicities)
   Z(H) <= Z(H') + 1 <= V. This is a statement about real x, so it applies in particular at integer x.
8. Descartes step. Let E be P_j or Q_j: <= 2 real zeros (with multiplicity), E(0) = 0, E(-1), E(1) > 0. If 0 is a
   double zero, there are no others, so E has constant sign on (-inf,0) and on (0,inf), positive by E(+-1) > 0.
   If 0 is a simple zero, E changes sign at 0, so since E(-1), E(1) > 0 there is a second zero z in (-1,0) or (0,1);
   that exhausts the 2 zeros, so E has no zero on (-inf,-1] or [1,inf) and is positive there by E(+-1) > 0.
   Either way E(n) > 0 for every integer n != 0 (in fact for all real |x| >= 1).
9. Conclusion. By 4, f_(j,k)(c_l) = 0 iff l = k; by 5, f_(j,k)(a_i) = 0 iff i = j-k; by 3, f_(j,k)(b_l) = 0 iff
   l = j; positive on every other vector, for every m (only integer arguments occur). With 1, 2, 6, t(j,k) is a
   2-face for every j = 1..4, k = 1..m, every m. QED.
   (Remark: the proof never needs the range of l-k or i+k-j, so it is uniform in m.)

## Machine checks (all in /home/claude/blitzB/B321/mine, written by me, exact rationals)
- verify.py: items 3-6 and 2 above, exact; also brute positivity of P_j, Q_j on |n| <= 40. ALL OK.
- direct.py: the given y_j G^(-k) on the full point sets, m = 4, 9, 25: zero exactly on the triangle, > 0 else.
- facecheck.py (independent of y_j): exact annihilator + exact 2D open-cone test. All 4m grid triangles are faces
  for m = 1..10, 16, 25, 40, 60; rays distinct; (1,..,1) > 0 on all points. Runtime 8 s for all.
- Controls: negctrl.py (m = 6): over all 969 triples, 168 are faces (all 24 grid triangles among them), so the
  checker does reject non-faces; lpctrl.py float LP agrees with the exact test on all 969 triples.
- Comparison with h1src/ (read only at the end): same data (lam, h, rows), same y_j printed by design; its checker
  uses the same 2D half-plane method plus an edge-disjointness test (trivial here: two grid triangles sharing two
  corners must have equal j and k). Its files import modules outside this folder, so I did not run them.
