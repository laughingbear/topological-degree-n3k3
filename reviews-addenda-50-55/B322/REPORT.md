# B322 REPORT: Lemma Q of helper h3

## 1. Verdict
**CORRECT** (with one trivial omission filled: the v's may not span R^r; restrict to their span). The corollary
R >= ((M-4)^{1/4} - 1)/16 is also CORRECT, under the standing assumptions that for a fixed row j all M triangles
t(j,k) exist and that the vectors a_i, b_j, c_k are pairwise distinct. Bonus: the proof actually gives m <= ceil(4rR)^r
(the "+r" is unnecessary), and with half-open cubes of side 1/(rR) even m <= ceil(2rR)^r.

## 2. Full proof of Lemma Q
Hypothesis: u_k in (R^r)*, v_k in R^r (k = 1..m), u_k(v_k) = 0, 1 <= u_k(v_l) <= R for k != l. Assume m >= 2 (else trivial).

(a) Spanning. Let W = span{v_k}, r' = dim W <= r. Restricting the u_k to W keeps all hypotheses. Since r + ceil(4rR)^r is
increasing in r, it suffices to prove the bound in W. So assume the v's span R^r.

(b) Basis. Among r-subsets of {v_k} pick B = (v_{i_1},...,v_{i_r}) with |det B| maximal (> 0; finite set). For any v_l write
v_l = sum_s beta_{l,s} v_{i_s}. Cramer: beta_{l,s} = det(B with column s replaced by v_l)/det B, and the numerator is the
determinant of another r-subset (or 0), so |beta_{l,s}| <= 1. Hence beta_l in [-1,1]^r for every l.

(c) Functionals. Put alpha_{k,s} = u_k(v_{i_s}). Then u_k(v_l) = sum_s alpha_{k,s} beta_{l,s} = alpha_k . beta_l (exact, by
linearity; all norms below are Euclidean norms of coordinate vectors, no ambient inner product is used).
- k not a basis index: every alpha_{k,s} is a value u_k(v_l) with l != k, so alpha_k in [1,R]^r.
- k = i_t a basis index: alpha_{k,t} = u_k(v_k) = 0, the others are in [1,R]; so alpha_k in [0,R]^r.
In both cases |alpha_k| <= R sqrt(r). (This answers the "(?)" in the sketch: it is just the definition of dual coordinates.)

(d) Separation. For k != l: 1 <= u_k(v_l) - u_k(v_k) = alpha_k . (beta_l - beta_k) <= R sqrt(r) |beta_l - beta_k|, so
|beta_l - beta_k| >= 1/(R sqrt r). This holds for ALL pairs, basis indices included; in particular the beta_l are distinct.

(e) Cube count. N = ceil(4rR). Cut [-1,1]^r into N^r half-open (closed on the outer boundary) cubes of side 2/N <= 1/(2rR).
Two points in one cube are at distance <= sqrt(r)/(2rR) = 1/(2R sqrt r) < 1/(R sqrt r), so each cube holds at most one
beta_l. Hence m <= N^r = ceil(4rR)^r <= r + ceil(4rR)^r.  QED

Sanity example (by hand): v_k = (cos th_k, sin th_k, 1) in R^3, u_k(x,y,z) = z - cos th_k x - sin th_k y, th_k = 2 pi k/m.
After rescaling, R = 2/(1 - cos(2pi/m)) ~ m^2/pi^2, and m <= 3 + ceil(12R)^3 holds with huge room. No numeric runs done
(not needed: every step is elementary and verified).

## 3. Corollary (quotient by b_j, r = 4)
- Scalings: fix a scaling with ratio R_0; multiply all functionals by one constant so that the global minimum positive value is
1; all positive values y(x) then lie in [1, R_0]. If the optimum R is only an infimum, apply the argument to R_0 -> R.
- Well-definedness: every y_(jk), k = 1..M, vanishes on b_j (b_j is a vertex of every t(j,k)), so y_(jk) factors through
R^5/<b_j> = R^4; u_k := induced functional, v_k := class of c_k. Then u_k(v_l) = y_(jk)(c_l) independent of representative.
(The classes of c_k may coincide or be degenerate a priori, but (d) shows they are pairwise distinct; nothing else is needed.)
- u_k(v_k) = y_(jk)(c_k) = 0. For l != k, c_l is not one of a_(j-k), b_j, c_k (distinctness of the configuration's vectors),
so y_(jk)(c_l) > 0, hence in [1, R_0].
- Lemma with r = 4: M <= 4 + ceil(16 R_0)^4, so 16 R_0 + 1 > ceil(16 R_0) >= (M-4)^{1/4}, i.e. R_0 > ((M-4)^{1/4} - 1)/16;
letting R_0 -> R gives R >= ((M-4)^{1/4} - 1)/16. Correct (and with the sharper count, R >= ((M)^{1/4} - 1)/16, or
R >= (M^{1/4} - 1)/8 via side 1/(rR) half-open cubes).
- Assumptions to state explicitly in the write-up: (i) the row j used has all M triangles t(j,k) as 2-faces with the stated
functionals; (ii) vectors a_i, b_j, c_k are pairwise distinct (so c_l is never a vertex of t(j,k) for l != k).
The open half-space condition is not used.
