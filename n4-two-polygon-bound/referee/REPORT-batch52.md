# Batch 52 cold review: P521 numerics + Fable replies F1, F2, F3

Referee working dir: /home/claude/batch52 (scripts t1..t13, core.py; inputs copied to ./inputs). All exact work uses Python
integers (det, cone membership by Cramer signs). Floats used only for optimisation, SDP, and the geometric linking check.

## Summary table

| Item | Verdict |
|---|---|
| A. M (Mmat) correct; u-independence on cycle space | CONFIRMED (exact, 3 configs x 6 u; Mmat identical to my independent build) |
| A(a) max ratio = best odd polygon, alt points | CONFIRMED n=5..9 (DNN dual certificate); n=10..16 CONFIRMED only as "polygon is a first-order KKT point" (Karp) + authors' multistart; global max UNVERIFIED there |
| A(d) DNN relaxation valid, values | CONFIRMED (all constraints valid incl. X[e,m+e]=0); n=6: 0.0407162; n=7,8,9 tight to <=3e-9 with verified dual certificates |
| A(c) cross ratios < 1/4 | CONFIRMED (and exhaustive for L,L'<=6 on 9 configs) |
| A(b) point climbs | CONFIRMED AS STATED but weak evidence (E1) |
| B1 lk(c,-c') = c^T M c', disjointness | CONFIRMED (independent geometric linking computation, 160 pairs incl. shared vertices and c=c') |
| B2 Triangle lemma / fan bound / (b) small cases | CONFIRMED (proof checked line by line; exhaustive exact tests, 0 violations) |
| B3 kappa/beta: beta<=4kappa (F1) vs beta<=6kappa (F2) | Both CORRECT; 4kappa is the sharper one (F2 is just weaker). (b)=>(W) CONFIRMED; (b')/N1 CONFIRMED WITH FIX (E4) |
| B4 F1 Prop 1, extreme points (F3 S2) | CONFIRMED |
| B5 F1 construction D | CONFIRMED exactly: lk = n-2 for k=2..8 (n=4..16), 3 perturbations x 3 u |
| B6 F1 16-cone budget (Prop 5) | CONFIRMED (900 random tests; Wr formula = geometric writhe on 12 cases); route (W') survives a quick test |
| B7 F2 3.1 positive clique | CONFIRMED WITH FIX (E2: sign error in explicit instance) |
| B8 F2 3.3 counterexample | CONFIRMED (lk(T,-y) = -5 exactly; sampled sup_G |lk(y,G)| = 3) |
| B8 F2 1.4 wall-crossing identity | CONFIRMED (hand algebra + u-independence numerics) |
| B8 F2 §4 Z_n-symmetric realisation | CONFIRMED n=7,9,11,13 (60-digit dets); minor caveat E6 |
| B9 F3 S1 Pfaffian, S5, S6 planar/fan, N1, I1, I2, I3 | CONFIRMED (S1 numerically; others by hand); I2 crude 1/20 derivation unclear (E5), true n=5 max is 1/25 (DNN-certified) |
| B9 F3 S6 bipolar, S7 three families, F1 two-curve version & identities, F2 3.2 | UNVERIFIED (not run) |
| F2 Thm 2.3 "(W) for nonnegative combinations" | CONFIRMED WITH FIX (E3: needs a conformal decomposition) |

No critical errors found. Errors: E1 moderate, E2-E6 minor.

## Errors
- **E1 (moderate, Part A(b)).** The n=11 climb started from "alt-moment-scaled" integer points whose integer rounding destroys the alternating chirotope (I reproduced the start exactly: only 98.5% of 4-subsets agree at n=11, 95.6% at n=12). It finished at 0.07407 < 10/121 = 0.08264, i.e. it never even reached the polygon value on 11 points. "Never exceeds the best polygon" is true but is very weak evidence at n=11; n=12 reached 0.082644. Two runs total.
- **E2 (minor, F2 3.1).** The explicit instance has a sign error: with alpha_j = -conj(lam_j)e^{-i psi}, beta_j = -conj(lam_j)e^{+i psi}, all C(k,2) cells have s=+1 but contain **-u**, not u (k=4..8: 0 cells contain u, all contain -u). Dropping the minus signs (alpha_j = +conj(lam_j)e^{-i psi} etc.) gives all cells positive and containing u (verified k=4..8). The construction's logic (sector argument) is right; only the explicit formula is off. Consequences in 3.1 are unaffected.
- **E3 (minor, F2 Thm 2.3 bullets 3-4).** "(W) holds for every circulation that is a nonnegative combination of cycles of length <= 5" needs a *conformal* decomposition: for a non-conformal combination the bound is in terms of sum w_i L_i >= ||z||_1, the wrong direction. F1 states it correctly ("conformal decomposition into triangles and quadrilaterals").
- **E4 (minor, F3 N1 and F2 1.2 wording).** (b') is implied by (W) for every pair, and copositivity of A <=> (W) is correct. But "applying (W) to x c*/L* + y c/L is *equivalent* to (b')" holds only when c, c' are conformal (no edge used in opposite directions); otherwise ||z||_1 < x+y and (W) on that cone is stronger than (b').
- **E5 (minor, F3 I2).** "deg(z) <= ||z||_1^2/20 at n=5 by Motzkin-Straus on the triangle-free Petersen graph": Motzkin-Straus with omega=2 gives 1/4, not 1/20; the derivation as written does not produce 1/20. The bound itself is true: the n=5 maximum is exactly 1/25 (DNN certified upper bound 0.0400000005, attained by a pentagon; positively spanning 5-sets have a unique chirotope up to reorientation), which answers F3 C1: (i) holds at n=5.
- **E6 (minor, F2 §4).** "Every SDP block-diagonalises into n blocks of size n-1": true for the PSD constraint after restricting to Z_n-invariant X, but the DNN entrywise X>=0 constraints do not block-diagonalise (they stay as linear constraints on the invariant parameters). Also note the remark only helps once M is replaced by the group average (which F2 says).

Not errors, but notes: F2's beta <= 6kappa is valid but weaker than F1's beta <= 4kappa (F2's polarisation uses only one of the two squares; F1's uses B(ac+bc') - B(ac-bc') with |deg| <= kappa||.||^2 on both). Both conclude correctly that (W) at 1/8 gives (b) only with 1/2.

## Part A details
- **M and u-independence (t1_uindep.py).** Independent exact build of M; identical to authors' Mmat on alt 7, 9, 12 with their U. B^T M B (cycle-space Gram) identical for 6 random u on rand7, alt9, rand9, while M itself changes with u.
- **DNN validity.** z=p-q with p=z+, q=z- (disjoint supports) gives x=(p,q)>=0, sum x = ||z||_1, A x = 0, X = xx^T satisfies X psd, X>=0, A X = 0, X[e,m+e]=p_e q_e=0; objective 1/2 x^T Q x = 1/2 z^T M z. Scale invariance makes sum X = 1 correct. So the DNN is a valid upper bound for sup deg/||z||^2.
- **My DNN (t5_dnn.py)** uses a directed-arc lift (N = n(n-1)), solved as primal and as an explicit dual; dual certificate verified independently: S = tJ - C - sym(B^T Y) - N with N>=0 enforced exactly off the zero pattern, lam_min(S) computed by numpy; bound = t + max(0,-lam_min) (valid since tr X <= sum X = 1 for X>=0).
  - n=5: 0.0400000005 (=1/25)
  - n=6: 0.0407162494 (authors 0.040716248; true max 0.04 by replicator over all 394 cycles, so DNN not tight at n=6, agreeing with authors)
  - n=7: 0.0612244926 vs 3/49 = 0.0612244898 (gap 2.8e-9)
  - n=8: 0.0612244911 (gap 1.3e-9)
  - n=9: 0.0740740744 vs 6/81 (gap 3.0e-10)
  "Tight" is meaningful to ~1e-9 (floating dual certificate with verified eigenvalue, not an exact rational certificate). n=10 not reproduced (time).
- **Own optimisers.** SLSQP on the lifted polytope (t4_opt.py) is weak (stalls below polygon values) and I do not rely on it. Replicator dynamics over ALL simple directed cycles (Prop 1 formulation, t6_cycleQP.py): alt5 0.04, alt6 0.04, alt7 0.0612245 = 3/49. Karp max-mean-cycle test at the best odd polygon c* (F3 I1/C3) for alt n=7..16: max mean of g=Mc* equals 2deg(c*)/L* in every case, so no vertex direction gives first-order ascent (ties not ruled out, so strict local maximality not established). Exact polygon degrees D(V) for consecutive alt V-gons rechecked (V=5..13).
- Authors' (a) values for n=10..16 are 1e-6..1e-5 below the polygon value (incomplete convergence, not a discrepancy).

## Part B details
1. **lk = c^T M c' (t2_linking.py).** Independent computation: dense geodesic sampling on S^3, stereographic projection, signed crossing count. 160 random pairs on 4 random 8-point sets (including shared vertices, shared edges and c'=c): |geometric lk| = |c^T M c'| in all cases, with one constant global sign (orientation convention of my projection); alt V=7,9: lk(G,-G) = 6, 12 = 2D(V). Disjointness of c and -c': proved by hand: a common point gives a nontrivial nonnegative linear dependency among <=4 distinct points (shared vertices merge coefficients), impossible in general position. CONFIRMED (F2 1.1, F3 S4).
2. **Triangle lemma (F2 2.1)** checked line by line: with u = -(t1+t2+t3)+eps g, cell (e in T, e'=(p,q) disjoint from T) contains u iff the unique dependency of {t1,t2,t3,p,q} is positive with the vertex opposite e having smallest coefficient (exactly one edge selected); e' meeting T in one vertex gives coordinates (-1,-1,-1,O(eps)), never in the cone; sign s(e,e') = sign phi(p) for each of the three edges (I checked the three permutation signs); conservation on {phi>0} gives F(+->-) <= 1/2||y||_1; no two consecutive +->- edges gives floor(L'/2). F1 Lemma 3 (great-2-sphere crossing argument) also correct. Fan bound and (b) for min(L,L')<=4 and (5,5): arithmetic correct; first open cases (5,6): 8 vs 7, (5,7): 9 vs 8, (6,6): 12 vs 9 correct.
   Exhaustive exact test (t3_fan.py, t3c_fan.py): all simple directed cycles of length <=6 on 3 half-space random 8-sets, 6 further random 8-sets (4 positively spanning), alt8, alt9, rand9 (up to 1.97e8 ordered pairs each); plus triangles vs all cycles of length <=8 on alt8: **0 violations** of the triangle lemma, the fan bound, or (b); triangle lemma tight in thousands of cases. Max c^T M c' over (L,L') on alt9: (5,5) 4, (5,6) 4, (6,6) 4 (all well below LL'/4).
3. **kappa/beta.** kappa <= beta/2, beta <= 4kappa (F1, F3 S3) correct; F2's beta <= 6kappa also correct but weaker. (b) incl. c=c' => (W) via conformal decomposition: correct. Copositivity of A <=> (W): correct. (b')/N1 algebra correct (delta = 1/(2V) - 3/(8V^2) checked; the sqrt(delta) simplification needs a >= -1/8, true under the conjecture); see E4.
4. **F1 Prop 1 / F3 S2.** Proof checked; KKT and second-order conditions correct; extreme points c/L correct (a simple cycle's support contains no other cycle). Numerically consistent (replicator over all cycles reproduces DNN values n=5,6,7 where tight).
5. **Construction D (t7_constrD.py).** Exact integers after scale 4000 and +-4 integer noise (relative 1e-3), general position checked: lk = 2, 4, 6, 8, 10, 12, 14 for k = 2..8, same for 3 perturbations x 3 u. Ratio (n-2)/(4n) -> 1/4. Consistent with the quadrilateral fan bound n. Note: (b) at L'=4 is already proved, so D shows sharpness of 1/4 at L'=4, not a violation.
6. **16-cone budget (t10_budget.py).** 900 tests (random polygons V=6..12, 3 u each): no violation, max lhs/bound 0.333; deg_u = deg_{-u} always. The cell-formula Wr_u agreed with an independently computed diagram writhe (projection from u, stereographic chart, numeric over/under) in 12/12 random cases. Bonus (F1 N2 lite, 300 random u): alternating V-gon V=9..23 has max_u |Wr_u| >= ((V-3)/2)^2 = 2D(V) - (V-3)/2, so (W') is NOT killed by this test (|Wr| >= 2|deg| - O(V) holds on the extremal family).
7. **Positive clique (t8_clique.py):** see E2.
8. **F2 3.3 (t11_gcnorm.py):** p,q,e3,e4 basis, X=10, delta=1e-3, integer-rounded at 1e7 with noise: T^T M y = -5 for 3 u; 2e5 random great circles give max |lk(y,G)| = 3 (sampling, not proof). **F2 1.4:** substitution checked by hand (Q_abc = 0 on circulations); the wall-crossing change is sum_d Pf_{abcd}, consistent with S1. **F2 §4 (t9_chiro.py):** for n=7,9,11,13 the relabelled points P_{j}, r=2j mod n, have identical chirotope to alt moment points (single global sign +1 over all 4-subsets; min|det| 0.03 at n=13), P_j = (-1)^r y(r pi/n) verified, and the step-(n-1)/2 orbit polygon has deg = D(n). Chebyshev fact verified by hand (odd-frequency trig polynomial: <=6 zeros on [0,2pi), antipodally paired).
9. **F3.** S1 Pfaffian formula: matching signs (+,-,+) checked by hand; numerically equal to 1/2 z^T M z to 1e-15. S5 trivial bound, S6 fan/planar: hand-checked (oscillation argument along a great circle is valid; alternation is along the curve, the oscillation bound r still follows). I1 derivative b - 2a*: correct in the lambda-simplex formulation; the converse (strict local max) holds via conformal decompositions near c*. I2 (t12_n5.py): 12 pentagons split 6/6 into deg +-1; positive pentagons share exactly 2 edges; c^T M c' = +-1 by orientation; triangle pair c^T M c' = 1 (ratio 1/9) confirmed; see E5. I3: correct (Caratheodory + general position gives a positively spanning 5-subset). I4 is superseded by P521. S7: UNVERIFIED (construction D from F1 independently confirms one family reaching 1/4 asymptotically).

## Literature / novelty flags
- F3: Negami 1991 and Adams et al. (stick numbers of links) are real lines of work, but the specific statement "they give only lk <~ (L+L')^2/4" is unverifiable here. Since (b) restricted to one open hemisphere is exactly "max linking number of two stick polygons in R^3 with L and L' sticks", a targeted literature search on the maximal linking number of stick links is warranted before any novelty claim for (b) or for the 1/4 constant.
- F1/F2 make no explicit literature claims; "new extremal family" (F1 §4) and the 16-cone budget are plausible as new but unverifiable without a search.

## Scripts
core.py (exact M, cycles), t1_uindep.py, t2_linking.py, t3_fan.py, t3c_fan.py, t4_opt.py (weak, not relied on), t5_dnn.py, t6_cycleQP.py, t7_constrD.py, t8_clique.py, t9_chiro.py, t10_budget.py, t11_gcnorm.py, t12_n5.py, t13_climbstart.py. Log: dnn9.log.
