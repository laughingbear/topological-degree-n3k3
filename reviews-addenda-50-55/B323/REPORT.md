# B323 REPORT -- h1's theorem "period-1 shift ansatz gives at most 4 rows"
## VERDICT: CORRECT (two cosmetic repairs, no real gap)
Repairs (both trivial, do not change the result):
1. (E3, V_nu = E) the case W = mu*I (G scalar on the complement, mu = rho) is not listed. It is killed by (Z): f_j lies in
   span{1, mu^t}. Add one line.
2. (E3, Jordan bullet) the formulas xi = w - c2/c1, xi' = j + w - h2/h1 and the window (1/(mu-1), mu/(mu-1)) hold for the
   normalisation G_W = mu(I+N). With G_W = mu I + N the window and xi change by a factor mu, but xi'-xi = j + mu(c2/c1-h2/h1) must
   still lie in (-1,1), so again <= 2 values of j. State the normalisation. (Also: mu<rho<1 and mu<1 Jordan are covered by
   t -> -t; say so.)
Per part:
| part | verdict | how |
|---|---|---|
| (0) nu_j > 0 | CORRECT | re-derived |
| (Z) dim <= 2 shift-invariant spaces | CORRECT | re-derived all four types (incl. lam mu < 0 via t=+-2, lam = -mu) |
| (D) <= 2 rows per 2-dim eigenspace, <= 1 per 1-dim | CORRECT | re-derived |
| (S1) (1^5) | CORRECT | re-derived; exhaustive sign enumeration {+,-,0}^5: no pattern survives (prog/signs.py) |
| (S2) (2,1,1,1) | CORRECT | re-derived; exhaustive enumeration over the 4 positions of the double space, free double sign: none survives |
| (S3) (2,2,1) etc. | CORRECT | re-derived (single row sees two bases) |
| (E3) rows outside E | CORRECT | re-derived (row in W sees nu^t and one other term, also for Jordan / scalar W) |
| (E3) reduction to z_j | CORRECT | re-derived f_j = z_j((G_W^t-1)c_W), q_j = z_j(G_W^-j(G_W^-s-1)h_W) |
| (E3) mu<1<rho | CORRECT | re-derived window (L, L rho/mu), L=(1-mu)/(rho-1); K(mu/rho)^j in (mu/rho, rho/mu) |
| (E3) 1<mu<rho | CORRECT | re-derived; monotonicity lemma re-derived via d/dt log = (1/t)[x/(1-e^-x) - y/(1-e^-y)] and checked in mpmath |
| (E3) one negative | CORRECT | re-derived the 3 sub-cases (middle base 1 / m^2 / rho^2), only middle m^2 survives; parity + open length-4 interval |
| (E3) both negative | CORRECT | re-derived (alternation at an end, or <= 2 terms) |
| (E3) Jordan | CORRECT AFTER REPAIR 2 (cosmetic) | re-derived |
| (E3) complex | CORRECT | re-derived: r != 1 incl. rational th (period average of cos is 0); r=1 rational: f(period)=0; irrational: phi = pi forced, <= 1 j |
| (E3) W scalar | GAP-trivial, REPAIR 1 | (Z) |
| (E3) (3,1,1) | CORRECT | re-derived: A t^2 + B t > 0 on Z\0 iff A > |B|; gives (0,1) and (j,j+1) windows |
| (E3) (2,2,1) | CORRECT | f linear in t |
| (E3) (2,1,1)+mu | CORRECT | re-derived: B<0<C (mu>1), window ratio mu, B' = h1 y2 independent of j, C' ~ mu^-j; row on mu sees {1,t} |
| (E3) dim >= 4 | CORRECT | re-derived ((1,1,1,1)+mu: 2 terms; (2,1,1,1): linear; scalar: 1 term) |
| (End) | CORRECT | re-derived: R <= sum of row-carrying eigenspace dims; equality 5 forces G diagonalisable with positive spectrum |
Missed-case search (task list): eigenvalue signs (all rows have nu>0 by (0); negative/complex eigenvalues only off the row spaces,
handled in E3 and in End via dims), Jordan types (all with geometric mult 3 listed: alg 3,4,5 -> (1,1,1), (2,1,1), (3,1,1), (2,2,1)),
complex pairs (E3 W, and in End they only lower the sum of dims), rows sharing eigenspaces ((D), E3). Nothing missed except repair 1.
Zero entries of c, h: covered (S1/S2 enumeration includes 0; E3 zero coefficients collapse to (Z)).
## Numerical / exact checks (prog/, all < 10 min, 1 core)
- signs.py: S1, S2 exhaustive -> no survivor.
- e3.py, cplx.py, cplx2.py: reduced z-LP (strict, max-margin, T=25), number of feasible j in [-30,30], 40 trials x 11 W-types:
  max 2 (diag cases, one-negative, Jordan mu>0), 0 (mu=-1, both negative, Jordan mu<0, complex r!=1, scalar).
  complex r=1: up to 5 at T=25 but 0 at T=200 and 2000 (truncation artefact); exact h_W = R(j0 th)c_W gives exactly {j0}.
- neg.py: one-negative case, 300 trials: every feasible set has m strictly between 1 and rho; 2-element sets are {j, j+2}.
- mono.py/mono2.py: every window "iff" (mu<1<rho, 1<mu<rho, Jordan, (2,1,1)+mu, (3,1,1)) 0 violations in 20000 cases on |t|<=60;
  monotonicity lemma 0 violations in mpmath (a float run gave spurious violations from saturation).
- full.py, jordanE.py: full 5-dim per-row LP straight from the definitions: 3-dim eigenspace with 8 offered rows -> <= 1 feasible;
  (3,1,1) <= 2; (2,1,1)+mu <= 1 and the row on mu never feasible; (2,2,1) 0.
## Derived again vs only read
Derived again by hand: every step (0) through (End). Only read: the Remarks (the 4-row family of sec. 1 that shows attainment, the
Laguerre reference). Side note: a short random search / hill-climb for a 4-row instance with G diagonal (per-row LP, T=20-25) found
none; inconclusive (the family's data is not in my folder), does not affect the upper bound, but whoever reviewed sec. 1 might
re-confirm attainment with its exact data.
