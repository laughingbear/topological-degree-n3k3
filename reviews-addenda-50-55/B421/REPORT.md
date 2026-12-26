# B421 cold read of P801 (sha256 f7e72cea...)
All statements of Parts 1 and 2 CORRECT after small repairs. Part 3 has no proof on the page; proved here for the infinite strip.
Repairs: (R1) Lemma Z Step 1: s, "positive multiple" -> nonzero (hyp. (i) has no positivity). (R2) "In particular": distinct labels must be distinct points.
(R3) Part 2 half-space: for m=1, c_1 lies in all 4 triangles and the sum of the y's is 0 there; use (1,1,1,1,1). (R4) Remark 3 wording; finite 3x3 version holds.
(R5) Part 3 needs its setting: strip infinite in both directions (or supports y_j G^-k). Finite m with G depending on m: not covered.

## Proof, one map G, infinite strip (k in Z), G b_j in R_{>0} b_j, c_k=G^k c, a_i=G^-i h, all t(j,k) 2-faces: at most 4 rows
Take y_j supporting t(j,0). f_j(t)=y_j(G^t c), q_j(u)=y_j(G^u h). f_j=0 only at t=0, q_j=0 only at u=-j, both >0 at other integers; y_j(b_i)>0, i!=j.
The c_k are infinitely many vertices, no 3 collinear, so the min. polynomial of G has degree >=3, eigenspaces have dim <=3. An eigenspace of dim 1, 2 holds <=1, 2 of the b's.
I. No real positive eigenspace of dim 3. Five rows force a basis of eigenvectors b_1..b_5, eigenvalues >0. f_j has coefficient sum_{l!=j, l in eigenspace} y_jl c_l:
 the two outer nonzero coefficients are >0, some coefficient <0, at least 3 are nonzero. Multiplicities:
 (2,2,1): drop the simple one: 2 terms left, impossible.
 (2,1,1,1): each simple j leaves + - +. Double in outer place 1: j=4 gives c_2<0<c_3, j=2 gives c_3<0. Double in place 2: j=1 gives c_3<0, j=4 gives c_3>0. Rest by t->-t.
 (1,1,1,1,1): dropping any one leaves positive ends and a negative: >=2 positive at each end and >=2 negative, 6>5.
II. Eigenspace E of dim 3; scale eigenvalue to 1. Then at most 2 rows, by type of G on R^5/E:
 mu!=nu real, !=1: f=const+A mu^t+B nu^t. Strict min at 0 forces A,B!=0 (so no b outside E is a row) and puts log|A/B| in an open interval of length log(nu/mu);
  q_j puts it in intervals which move by exactly this length when j moves by 1: an open interval meets at most 2.
  One negative, mu=-m: boundedness below, A<0<B (m>1), window from t=2 against 0 has length 2log(n/m), and the sign of q_j fixes the parity of j: again <=2. m=1 or both negative: impossible.
 scalar mu: f(1), f(-1) (mu>0) or f(1), f(2) (mu<0) have opposite signs/zero: impossible.
 Jordan mu!=1, G=mu(I+N): mu^t(A+Bt), B!=0, A/B in an open interval of length 1, shift 1 per j: <=2. mu<0: unbounded below.
 complex r e^{i theta}: r!=1 unbounded below; r=1: f=R(1-cos theta t), theta/2pi irrational, y fixed up to scale: <=1.
 eigenvalue 1 again: (2,1,1)+mu: Bt+C mu^t, ratio window of factor mu, <=2; mu<0 impossible. (3,1,1): Bt+D t(t-1)/2, B/D in (0,1), shift 1: <=2. (2,2,1): min. polynomial degree 2, impossible. QED
Period p (c_{k+p}=G c_k, a_{i-p}=G a_i): I uses only the orbit of c_0: <=4. II gives <=2 per residue class of j mod p: <=2p. So max(4,2p); for p=2 the bound 4 is PROVED.

## Period 2, 3 rows in one eigenspace, every m: exact example
G=diag(1,1,1,1/7,7), b_j=e_1,e_2,e_3; c_0=(-2.2683,-0.3244,-2.4176,2.4203,1.7237), c_1=(-2.5152,-1.0464,-1.526,1.4133,2.8162),
a_0=(-1.7934,-0.0525,-1.6854,0.7136,2.873), a_1=(-0.9598,-0.8169,-1.966,3,0.7566); c_{k+2}=G c_k, a_{i+2}=G^-1 a_i.
Exact functionals for the 6 orbits: positive on shifts -4..4, growing at both ends, coefficients of (1/7)^t and 7^t positive, so convex: positive for all shifts (two_allm.py).

## Tests
part2.py exact: m=1..24,40 all faces; functionals m=1,2,5,30; controls 16/32, 17/32 reproduced. part1.py exact: rank-6 example, F_2 pairs d<=4 (excess 1 and 3 reached, never passed).
rows.py FLOAT: 1500 samples for each of 5 types in II, never more than 2 rows. search.py FLOAT, about 8 min: 5 rows, finite m=2..5, none found (weak evidence).
Not checked: citations P654, S16; margins 0.79; authors' programs; F_3 tests; GUESS and margin-0 searches.
