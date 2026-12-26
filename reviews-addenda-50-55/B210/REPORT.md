# B210: rerun of the L9 certificate with safe arithmetic (audit item A4), 2026-12-25

## 1. Verdicts
| item | verdict | reason in one line |
|---|---|---|
| A4: certificate `cert_m40.json` of B124 section 5 (lambda > 1/8) | **CORRECT, and stronger than stated** | With exact cosines, exact-checked coefficients and outward-rounded arithmetic, the largest light-edge load over ALL angles is <= 0.99718, so lambda >= 0.13952 (B124: 0.13736). |
| B124's own bound "load <= 1.01289" | CORRECT but loose | True largest load is 0.9971638 (at angle 3.1268 rad = 179.15 deg); B124's intervals near 179 deg were too wide for its endpoint bound. |
| Density formula R_m used by the certificate | CORRECT | Re-derived from the 2x2 Wishart density; closed form via 2F1 matches the integral to 1e-33; integrates to 1; Monte Carlo agrees. |
| The 23 maps of the certificate | CORRECT | Exact integers: all 117 tetrahedra positive (one common orientation for all 23 maps), degree +35 at 5 random points each. |
| LP model against Theorem A (normalisation, factor 2) | CORRECT | lambda = (35/2) sum w under sum_j w_j sum_(light e) R <= 1, re-derived from unordered pairs; ideal value 35/234 comes out right. Heavy edges add <= 59/p. |
| Lemma 1 (covers) for the V18 sphere, as needed by L9 | CORRECT | V18 is an integer homology 3-sphere; own Z_p x Z_p covers built for p = 5, 7, 11 and checked exactly. |
| **L9** "closed 3-manifolds: constant >= 0.137" | **CORRECT WITH REPAIR** | Numerical part is now rigorous (>= 0.1395). Repairs: "oriented" in the statement; Theorem A still rests on one reader (B124) and its three fixes must be written into the proof. |
| Use: ledger section 5 row 1 (sharpen Theorem M) | CORRECT | Follows from L9; add "oriented"; may cite 0.1395. |
| Use: ledger section 4 row 2 ("4deg <= E + bV for spheres or manifolds, any b": L9) | **CORRECT WITH REPAIR (wrong source)** | For manifolds L9 implies it, but the direct source is Corollary 1 (exact covers); for SPHERES L9 says nothing; the source there is Theorem S (B124 section 3). |
| Use: P647 section 1 last row, section 2 first bullet | CORRECT WITH REPAIR (status words only) | The statement holds; "needs interval arithmetic" is now done; add "oriented". |
| Extra use found: NEW-WAYS report R2 (N3 to N5), line 136, remark on (CS) | CORRECT | Correct use of L9; "up to rounding" can be dropped. |

My own derivations (density lemma, closed form, the bound program) are UNREVIEWED until somebody else reads them.

## 2. What exactly is claimed, and the arguments

### 2.1 The claim
- *Constant.* c*_M = limsup over V of max |deg|/V^2 over closed ORIENTED triangulated 3-manifolds K with V corners (all corner links 2-spheres; no convexity, not necessarily spheres) and corner maps C with every tetrahedron's 4 vectors independent. deg = signed count of tetrahedra whose open cone contains a generic point. (Degree needs an orientation, so "oriented" must be in the statement; the examples are oriented.)
- *Family.* Base: the V18 sphere (18 corners, 117 tetrahedra, map of degree 35, all tetrahedra positive) with its 5 disjoint induced cycles (0 2 6), (1 12 10 17), (3 4 8), (5 11 14 15), (7 9 16 13): 18 heavy edges on the cycles, 117 light edges. Z_p x Z_p covers branched over the cycles (Lemma 1): 18p corners, 117p^2 tetrahedra, degree 35p^2; each light edge lifts to all p x p pairs of lifts, each heavy edge to p edges. Theorem A spreads very many such covers, edge-disjoint, on one common corner set on S^3 (Pippenger/Kahn nibble), and joins the link components at each corner (O(V^2/p) local moves). The result has huge first homology; it says nothing about spheres.
- *Map of each copy.* U S^(1/2) C_j: C_j one of the 23 integer maps of the certificate, S ~ Wishart_4(40) (S = G^T G, G a 40x4 Gaussian matrix), U uniform rotation. det(U S^(1/2)) > 0, so all signs and the degree +35 are kept.
- *What the certificate checks.* With w_j = w_e12_j / 10^12 (sum = 0.007950542987 exactly), the light-edge load L(theta) = sum_j w_j sum_(light e) R_40(cos theta | rho_je) must be <= Lmax for all theta in [0, pi]; then lambda >= (35/2) sum w / Lmax. It does not check Theorem A, Lemma 1, the heavy edges or the density formula; I checked those separately (2.3 to 2.5).

### 2.2 Normalisation (re-derived)
n_j copies of type j on V corners; a pair of small regions A, B holds V^2 mu(A)mu(B) unordered corner pairs. A light edge of a copy lands in {A, B} with probability 2 R mu(A) mu(B) (both orders; R is the density of the pair relative to mu x mu, symmetric). Capacity: sum_j n_j p^2 sum_e 2R <= V^2, i.e. sum_j w_j sum_e R <= 1 with w_j = 2 n_j p^2 / V^2. Degree: sum_j n_j 35 p^2 = (35/2)(sum w) V^2. Check: R = 1 gives sum w <= 1/117 and lambda = 35/234 = 0.1496, the stated ideal value (each copy needs 117p^2 of the V^2/2 pairs). So the certificate's objective 17.5 sum w and constraint "load <= 1" are the right ones.

### 2.3 Density lemma (my derivation; classical: Fisher 1915, Hotelling 1953)
x, y unit vectors in R^4 with x.y = rho, |rho| < 1. S^(1/2)x . S^(1/2)y = (Gx).(Gy), so the 40 rows give independent normal pairs with correlation rho and the 2x2 matrix A of their sums is Wishart_2(m, Sigma). Its density c|A|^((m-3)/2) exp(-tr(Sigma^-1 A)/2) with a11 = t e^v, a22 = t e^-v, a12 = r t (Jacobian 2t^2) and the t-integral gives
f(r) = ((m-1)/pi) (1-rho^2)^(m/2) (1-r^2)^((m-3)/2) J_m(rho r), J_m(x) = int_0^inf (cosh w - x)^(-m) dw
(using Gamma((m-1)/2) Gamma(m/2) = 2^(2-m) sqrt(pi) Gamma(m-1)). Two independent uniform points of S^3 have cosine density (2/pi) sqrt(1-r^2); by the uniform rotation the pair is uniform given its cosine, so R_m = ((m-1)/2)(1-rho^2)^(m/2)(1-r^2)^((m-4)/2) J_m(rho r): exactly B124's formula.
Closed form (substitute sinh(w/2) = sqrt((1-x)/2) tan phi, expand, Beta integrals):
J_m(x) = sqrt(pi/2) Gamma(m)/Gamma(m+1/2) (1-x)^(-(m-1/2)) F((1+x)/2), F(z) = 2F1(1/2, 1/2; m+1/2; z), a series with positive terms, F(0) = 1, F(1) = 1.0063490 (Gauss).

### 2.4 The safe bound (method)
On an interval [ra, rb] of r = cos theta, each term w_j R is at most W_je (1 - min r^2)^18 (1 - x+)^(-39.5) U(z+), with x+ >= max of rho r over the box, z+ = (1+x+)/2, because (1-x)^(-39.5) and F are increasing in x and the max of rho r is at a corner of the box. Inputs: rho enclosed by floats and checked with exact fractions (width <= 4.4e-16); W_je >= w_j (39/2) c_40 (1-rho^2)^20 checked as fractions (c_40 = 39! 40! 4^40/(80! sqrt 2), sqrt 2 bounded by fractions); U = upper table of F at i/20000, computed in integers rounded up with a geometric tail bound, F(1) for the last nodes. Floats: only +, -, *, /, sqrt (correctly rounded), next-float steps outward, and a final factor 1 + 1e-11 (the rounding of the whole chain is below 4e-13 relative). The intervals cover [-1, 1] exactly; intervals with bound above a target are cut into 8 and redone.

### 2.5 Result
| run | intervals | largest load bound | certified lambda |
|---|---|---|---|
| target 0.998 | 252,623 | 0.997999979 | 0.139413 |
| target 0.99725 | 335,455 | 0.997249985 | 0.139518 |
| **target 0.99718** | 371,343 | **0.997179983** | **0.139527** |
Lower side: L(3.126796) = 0.997163757 (30 digits, both with the closed form and with direct quadrature of J). So the largest load of B124's weights lies in [0.9971637, 0.9971800], and these weights give lambda in [0.139527, 0.139530]. Certified: **lambda >= 0.13952 > 0.137 > 1/8** (margin over 1/8: 11.6 percent).
Heavy edges (18p per copy against 117p^2 light) add at most 59/p to the load (float estimate, largest at 3.069 rad), so lambda(p) >= 0.13913/(0.99718 + 59/p) -> 0.13952 as p -> infinity: p must go to infinity after the measure is fixed (this is B124's fix 1, order of choices).

### 2.6 Lemma 1 for V18 (own check)
V18 has integer homology (Z, 0, 0, Z) and all corner links 2-spheres, so it is a homology 3-sphere and H_1 of the complement of the 5 cycles is Z^5 on the meridians: the covers exist for every prime p >= 5 (5 pairwise independent vectors in Z_p^2). My own construction (holonomy 0 round light edges, m_c round heavy edges, corner lifts = components) for p = 5, 7, 11 gives (V, E, F) = (90, 3015, 2925), (126, 5859, 5733), (198, 14355, 14157): closed, coherently oriented, connected, all corner links 2-spheres, light edges -> all p x p pairs, heavy edges -> p edges, all tetrahedra positive. Agrees with B124.

### 2.7 Repairs, in words that can be pasted
- **Ledger L9:** "| L9 | closed ORIENTED 3-manifolds (corner links 2-spheres; not spheres, not convex): constant >= 0.1395 (> 1/8) | Theorem A of route B (read by B124; its three fixes: order of choices eta, partition, p, N; only the plain Pippenger/Kahn count is needed since every copy is a V18 cover of degree +35p^2; the joining step needs a reserved small share of pairs and a greedy count) + certificate cert_m40.json (B124), rerun with exact cosines and outward-rounded arithmetic by B210: largest load <= 0.99718, lambda >= 0.13952; covers rebuilt by B210 for p = 5, 7, 11 |"
- **Ledger section 4 row 2:** split into "| 4deg <= E + bV on closed oriented 3-manifolds, any b | Corollary 1 of route B: exact covers of V18 with V = 18p, 4deg - E = 23p^2 - 18p (B124, B210); also follows from L9 |" and "| 4deg <= E + bV on 3-spheres, any b | Theorem S of route B (B124 section 3, CONFIRMED WITH FIXES; the spheres K_p were not built). Not from L9 |".
- **Ledger section 5 row 1:** "| sharpen Theorem M using only 'closed oriented 3-manifold', to reach 1/8 | cannot go below 0.1395 (L9, rerun B210); it may still give a constant below 3/16 |".
- **P647 section 1, last row, status:** "B124; numerical input rerun with safe arithmetic by B210: lambda >= 0.13952 (largest load <= 0.99718; B124's 1.01289 was valid but loose)". **Section 2, first bullet:** "closed oriented 3-manifolds ... below 0.1395".
- **NEW-WAYS report R2, line 136:** drop "up to rounding".

## 3. Checked by computer (all in /home/claude/solve/rv/B210/work/, `python3 -I`, `ulimit -v 4000000`)
Inputs: [a folder of ours] (sha256 ba8d7e25...621c), extracted to `../ext_allshapes/`; B124 = `allshapes/review/R3`. None of B124's programs was run; all code is mine.
| program (output) | result |
|---|---|
| exact_part.py (exact_part.out) | V18: 117 tetrahedra, every triangle in 2, links 2-spheres, orientable; cycles disjoint, cover all corners, induced, 3-cycles not triangles; 117 light edges joining different cycles; 23 maps: all tetrahedra positive, degree +35 at 5 points each |
| formula_check.py (.out) | closed form = quadrature, max relative difference 9.7e-34 at 9 points; density integral 1 for 5 values of rho; Monte Carlo CDF within 5e-4 |
| prep.py (.out) | exact cosines and coefficients; light rho in [-0.999890, 0.968780]; sum w = 7950542987e-12 |
| ftable.py | F table, 20,000 nodes, 200 terms, rounded up; matches mpmath |
| shape.py | float scan, 200,001 angles: largest load 0.997164 at 3.126796 |
| bound.py (bound_T0998.out, bound_T099725.out, bound_T099718.out) | table 2.5 |
| crosscheck.py (.out) | 80 points: 30-digit value <= safe bound at every point, ratio <= 1.0000006 |
| extras.py (extras.out) | quadrature value at the argmax 0.997163756842559; heavy-edge load about 59 per unit (float estimate, not safe; only needed as "finite") |
| homology.py (.out) | V18 homology Z, 0, 0, Z |
| cover.py (cover_p5/p7/p11.out) | 2.6 |

**Not checked:** Theorem A line by line (I re-derived its normalisation and agree with B124's three fixes, but did not write the nibble and joining proofs out, nor read Kahn's paper); Theorem S and anything about spheres; that V18 is a 3-sphere (only homology sphere, which is enough here); the certificates for m = 30 and 50; the finder's Monte Carlo value 0.1364; B124's own cert.py run.
