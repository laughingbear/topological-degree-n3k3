# B429 cold read of NEW-PROOFS.md (A to D)

| Part | Verdict |
|---|---|
| A, given inequalities T_D <= 2N_D, N_D <= 2T_D + 4H_D | CORRECT (I proved both, see below) |
| A1, A2 | CORRECT |
| B, at most 4 rows | CORRECT AFTER REPAIR (one false sub-step, harmless; several steps too short) |
| B, period p: max(4,2p) | CORRECT (one sentence to add) |
| C, construction | CORRECT |
| C, title "the bound is reached" | the bound itself is not in the file: NOT CHECKED |
| D | CORRECT; one step needs a line; hypothesis can be weakened |

All steps were derived again by me. Tests are not proofs.

## A
*T_D <= 2N_D.* A triangle holds one edge of each opposite pair, so a tetrahedron with a low triangle is in N_D. Each triangle is in 2 tetrahedra, each tetrahedron has 4 triangles: 2T_D <= 4N_D.
*N_D <= 2T_D + 4H_D.* At most 2T_D tetrahedra have a low triangle. If one in N_D has none, its high edges hit all 4 triangles and contain no opposite pair, so they are exactly the edges of one triangle bcd; the three edges at the fourth corner a are low. In the link of b (a simple planar graph) this gives a triangle c,d,a with the edge cd between two high corners (corners = high edges at b). With h_b high corners there are at most 3h_b such edges, each in 2 triangles, so at most 6h_b. Sum over b: 3*bad <= 6*2H_D, so bad <= 4H_D.
A1: N_D <= N_D' <= 2T_D' + 24F/D' and F = E-V <= V(V-3)/2; let V grow, then D'. A2: greedy choice, each member blocks itself and at most 3(D-2) others; upper bound as written. Wording: the o(V^2) statements are about a family of spheres with V -> infinity.

## B: what needed repair
1. FALSE sub-step: "scalar mu<0: f(1), f(2) have opposite signs/zero". For -1<mu<0 both can be positive (mu=-1/2, A=-1: 3/2 and 3/4). Use t=2 and t=-2. (Also the minimal polynomial has degree 2, so this type cannot occur at all.)
2. "window from t=2 against 0" needs t=2 AND t=-2; the cases m<1 and n=m are not mentioned.
3. Not said: h and c have non-zero parts wherever needed. This follows from "no three a_i, no three c_k in a 2-dimensional subspace".
4. Two rays b, -b in one line must be excluded.
The list of cases is complete.

### Clean proof of B
Notation: a "row" is a label j. Put y_j = the functional of t(j,0), f_j(t) = y_j(G^t c), q_j(u) = y_j(G^u h). As a_i = G^(-i)h: f_j = 0 at t=0 and > 0 at other integers; q_j = 0 at u=-j and > 0 at other integers. Also y_j(b_j)=0, y_j(b_i)>0 for i != j.

**Preliminaries.** The span of c, Gc, G^2c, ... has dimension >= 3, otherwise all c_k lie in a 2-dimensional subspace; the same for h. (*) So the minimal polynomial of G has degree >= 3, and every eigenspace has dimension <= 3 (dimension 4 or 5 gives degree <= 2). Each b_j is an eigenvector with positive eigenvalue. A line holds at most one b: b_i = -s b_j (s>0) would give y_j(b_i)=0. A 2-dimensional eigenspace holds at most two, by hypothesis.

**Case I: no positive eigenvalue has a 3-dimensional eigenspace.** Suppose five rows. The eigenspaces of positive eigenvalues have total dimension <= 5 and each holds at most as many b's as its dimension. So they are all filled and b_1..b_5 is a basis. Write c = sum c_l b_l. In f_j the coefficient of the eigenvalue x is the sum of y_j(b_l)c_l over l != j with eigenvalue x. For a simple x it is 0 or has the sign of c_l. Since f_j is positive for t -> +-infinity and f_j(0)=0, the first and last non-zero coefficients (eigenvalues in order) are > 0 and some other is < 0. (**)
- (2,2,1): dropping the simple one leaves 2 terms; (**) needs 3.
- (2,1,1,1): dropping a simple one leaves 3 terms, so signs + - +. Number the places 1..4 by eigenvalue. Double at place 1: j=4 gives c_3>0, j=2 gives c_3<0. Double at place 2: j=1 gives c_3<0, j=4 gives c_3>0. Places 3, 4: replace t by -t.
- (1,1,1,1,1): dropping the first non-zero c_l shows that the next non-zero one is also > 0; the same at the other end; dropping a negative one shows there are two. The two positive pairs lie on different sides of the negative ones, so 6 <= 5, a contradiction.
Hence at most 4 rows.

**Case II: a positive eigenvalue has a 3-dimensional eigenspace.** Then at most 2 rows. Divide G by the eigenvalue (this only rescales the a_i, c_k by positive factors); it is now 1. Let mu, nu be the eigenvalues on the 2-dimensional quotient. Put e=1 if no real one is negative, else e=2; M=mu^e, N=nu^e. Only t = +-e is used for real eigenvalues. Below C, C' are constants, and q_j is recentred by u = v-j, so v -> q_j(v-j) has its strict minimum at v=0, as f_j has at t=0; it must satisfy the same conditions as f_j.

(1) *mu != nu real, both != 1.* f_j = C + A mu^t + B nu^t with A = y_j(c_mu), B = y_j(c_nu). By (*) c_mu, c_nu are not 0 and h_mu = alpha c_mu, h_nu = beta c_nu with alpha, beta != 0. So q_j(v-j) = C' + alpha A mu^(-j) mu^v + beta B nu^(-j) nu^v.
If M=1 or N=1 or M=N, then f_j(e)-f_j(0) and f_j(-e)-f_j(0) have the form K(R-1) and K(1/R-1), R>0: opposite signs or 0, impossible. Otherwise let M<N, X=A(M-1), Y=B(N-1). t=e and t=-e give X+Y>0 and NX+MY<0. So (N-M)X < -M(X+Y) < 0, thus X<0<Y and M/N < |X|/Y < 1. So the signs of A, B are fixed, and log|A/B| lies in a fixed open interval J of length log(N/M). For q_j: log|A/B| + log|alpha/beta| + j log|nu/mu| lies in J too. If an eigenvalue is negative, the fixed sign of its coefficient (alpha A mu^(-j) or beta B nu^(-j)) fixes the parity of j. So the allowed j have step e and the intervals for log|A/B| move by e log|nu/mu| = log(N/M) = |J| per step. They are disjoint; J meets at most 2 of them.

(2) *mu = nu, scalar on the quotient, mu != 1.* Minimal polynomial of degree 2, impossible.

(3) *mu = nu != 1, Jordan block mu(I+N), N^2=0.* With c', h' the parts in the block: f_j = C + mu^t(A+Bt), A=y_j(c'), B=y_j(Nc'); by (*) Nc', Nh' != 0, so h' = rho c' + sigma Nc', rho != 0, and q_j(v-j) = C' + mu^(-j) mu^v (rho A + sigma B - j rho B + v rho B). If mu=-1, f_j(+-2)-f_j(0) = +-2B, impossible. Otherwise t=+-e gives, with S=A(M-1): S + M e B > 0 and S + eB < 0. So (M-1)B>0, the sign of B is fixed, and A/(eB) lies between -M/(M-1) and -1/(M-1): A/B lies in a fixed open interval of length e. For q_j: A/B + sigma/rho - j lies in the same interval, and for mu<0 the sign of mu^(-j) rho B fixes the parity of j. At most 2 rows.

(4) *Not real, r exp(+-i theta).* f_j = C + r^t w(t), w(t) = R cos(theta t + phi). R=0 makes f_j constant, impossible. w has mean 0 and is not identically 0, and it is almost periodic, so w(t) < -eps for infinitely many t -> +infinity and also t -> -infinity; for r != 1 f_j is unbounded below. For r=1: theta/2pi is irrational, else f_j returns to 0. So the infimum of f_j is C-R, it must be f_j(0)=0, and phi=pi: f_j = R(1 - cos theta t). So y_j on the plane block is the same for all rows up to a positive factor (c', Gc' span it). Then q_j(u) = C' - R' cos(theta u + psi), R'>0, psi the same for all rows, strict minimum at u=-j: theta j = psi mod 2pi, at most one j.

(5) *mu != 1, nu = 1: blocks (2,1,1) for 1.* f_j = C + Bt + A mu^t, B = y_j(Nc), A = y_j(c_mu), N = the nilpotent part on the generalized eigenspace of 1, of rank 1. By (*) q_j(v-j) = C' + rho B v + sigma A mu^(-j) mu^v, rho, sigma != 0. For mu=-1, t=+-2 gives +-2B>0, impossible. Otherwise t=+-e: eB > A(1-M) and eB < A(1-M)/M. So A(1-M)^2/M > 0, A>0, and eB/A lies strictly between 1-M and (1-M)/M: fixed sign, log|B/A| in an interval of length |log M|. For q_j it moves by j log|mu|; for mu<0 the sign of sigma A mu^(-j) fixes the parity of j. At most 2 rows.

(6) *mu = nu = 1.* Blocks (2,2,1): degree 2, impossible. Blocks (3,1,1), G=I+N: f_j = C + Bt + D t(t-1)/2, B=y_j(Nc), D=y_j(N^2c). t=+-1: 0<B<D. By (*) Nh = rho Nc + sigma N^2c, N^2h = rho N^2c, rho != 0, and q_j(v-j) = C' + (rho B + sigma D - j rho D)v + rho D v(v-1)/2. So B/D and B/D + sigma/rho - j both lie in (0,1): at most 2 rows.

(1)-(6) are all types of an invertible real 2x2 quotient with the eigenspace of 1 of dimension exactly 3. QED

**Period p.** Case I uses only y_j on the b's and on the orbit c_(pt) = G^t c_0: <= 4 rows in all. Case II for one residue class j = j_0 + ps: a_j = G^(-s) a_(j_0), so take h = a_(j_0) and put s in the place of j: <= 2 rows per class, <= 2p in all. (*) holds since each orbit is part of the c_k or a_i.

## C
Weight(A)/weight(B) = const*(a-u)(b-beta)/((a-alpha)(b-v)), const depends on c only: confirmed. Strict monotonicity uses u<alpha<a, v<beta<b. To add: edges ac (beta=v), bc (alpha=u) and ab (one point (a,b)) do not lie in the open rectangle; two edges ac, a'c lie on different lines through c; the point (a,b) of one member is outside the closed rectangle of the others in its cell; closed rectangles [xs+1/2, xs+s] x [ys+1/2, ys+s] of different cells are disjoint. In the planes z=0, 1 a member has only its corner. Members of different cells share at most one of a, b, never both.

## D
Line to add for "one + and one -": let x be inside P, y -> x generic. The + tetrahedron and the - tetrahedron containing y have x in their closed sets, so x lies in an open face of a + tetrahedron and of a - tetrahedron. These faces are inner, hence have one sign each, so they are two different simplices; the hypothesis allows no more. At a border point the single simplex is a face of both, so the two parts have the same border complex, that of P, and share nothing else.
In the step "4 there": choose x on the triangle, off all other triangles (possible, since no two triangles lie in one plane).
Stronger than stated: the first hypothesis alone (generic inside points in exactly two tetrahedra) is enough. The star of an inner simplex, all of one sign, covers a neighbourhood at least once, and generic points lie in only one tetrahedron of that sign; so no other simplex of that sign passes there. On the border, general position leaves only the faces of P.

## Tests (own programs t.py, d.py, r.py, exact fractions)
- A: 131 spheres (cyclic and random bistellar), all D: no failure (M tested by one greedy family).
- B, case I: all 360 sign patterns with zeros, all orders: none survives. Case II: 14 types, 60 to 250 random (c,h) each, |t|<=14, |j|<=7, 5x5: never more than 2 rows; 2 is reached for ++, +-, Jordan mu>0, (2,1,1) mu>0, (3,1,1); 0 for every type the author calls impossible. Rotation: 2 can appear with |t|<=14 (cut-off effect), <=1 with |t|<=70 (25 trials).
- C: (s,k) = (1,3),(2,1),(5,1),(2,2),(3,2),(2,3),(3,3), two random choices of c each: all pairs exact, free.
- D: random points, spheres with 5 to 7 corners: 729 cases with cover 2, all satisfy the claim. One more case passed the 60-point filter but really has a region of cover 0, so it is outside the hypothesis.

## Overstatements
- C: "the bound is reached with constant 1" needs the upper bound with constant 1; not in the file. Proved here: a lower-bound example of size (|A||B||C|)^(1/2).
- B: "at most 4 rows" is an upper bound only; nothing here shows 4 (or 2p) is reached. It needs the infinite strip (all integers k); nothing follows for finite pieces.
- B's heading says "all t(j,k) 2-faces"; the strict positivity on all other vectors is what is used.
