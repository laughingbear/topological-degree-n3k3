# B320 REPORT: cold read of Lemma Z (window B)

**VERDICT: Lemma Z is CORRECT.** Steps 1, 2, 3 and 4 are CORRECT, and Remarks 1, 2 and 4 are CORRECT. There are three small wording points, listed below. None of them is a gap. Remark 2 is confirmed by an explicit rank-6 construction. Step 3's bounds are confirmed by exhaustive and random exact tests, and both bounds are reached.

| Part | Verdict | How checked |
|---|---|---|
| Setup: S, T, U and their label actions | CORRECT | derived again |
| Step 1: the cyclic subspaces have dim >= 3 | CORRECT | derived again |
| Step 2: joint eigenspace splitting, the three lines | CORRECT | derived again |
| Step 3: pairwise <= dim V + 1, triple <= dim V + 3 | CORRECT (one small case to add, below) | derived again and tested by computer |
| Step 4: count 9 > 8 | CORRECT | derived again |
| Use of complex numbers | CORRECT | derived again (only complexified dimensions and generalized eigenspaces are used) |
| Remark 1 | CORRECT | derived again |
| Remark 2: rank 6 allows it | CORRECT for conditions (i) and (ii) | explicit construction, checked exactly |
| Remark 3 | read only | interpretation, not checked |
| Remark 4 | CORRECT | derived again |

## What I derived again (everything in the proof)
- **Setup.** S = rho(d,d) fixes every a-ray, T fixes every c-ray, U = S T^-1 fixes every b-ray. They commute because rho is a homomorphism from an abelian group.
- **Step 1.** S T^n p_a0 = s T^n p_a0. Z_a = C[T] p_a0 because T is invertible. Condition (ii) gives three non-coplanar vectors, so dim Z_a >= 3. The same holds for b and c.
- **Step 2.** On V_x, S - s is invertible unless sigma_x = s, and then its kernel is ker N_x. Along L_a the tau_x are distinct, so the spectral projections are polynomials in T and the T-cyclic space splits. For b: Uv = uv on V_x exactly when Nv = Mv. Along L_b the sigma_x are distinct. Any two of the three line equations fix x, so two lines meet in at most one character.
- **Step 3.**
  - Pairwise: all pairwise intersections lie in ker N ∩ ker M. Each chain meets that set in its bottom line only.
  - Triple: from Nz = My we get a vector in K = C_a ∩ C_c, and then dim(C_b ∩ (C_a + C_c)) <= 2.
- **Step 4.** At least 9 is needed, but at most 5 + 3 is possible, in both the concurrent case and the triangle case.

## Repair / wording points (none of them is a gap)
1. **Step 3, case k = 1.** The sentence "one linear condition, so dim Q <= 3" needs one more case. If the map (y,z) -> My - Nz is zero, then My = 0 and Nz = 0 for all y and z. Then l_a, l_c <= 1 and dim Q <= 2. So dim Q <= 3 holds in all cases.
2. **Positivity of mu is never used.** Any nonzero scalars work. So projective symmetries with negative multipliers are excluded too, and the "in particular" holds for them as well.
3. **"Vertices of a convex 4-polytope."** A polytope has finitely many vertices, but G_inf has infinitely many labels. So only the "convex hull of infinitely many points" reading has content. It also needs an injective labelling, which condition (ii) already forces.

## Computer tests of Step 3 (my own programs, in /home/claude/blitzB/B320/code/)
The largest chain lengths were computed exactly: l = min k with rank[A; B^k] = rank A.
- **step3_test.py (exhaustive).** It runs over all commuting strictly upper triangular nilpotent pairs over F_2 for d <= 5 (62464 pairs at d = 5) and over F_3 for d <= 4 (41553 pairs at d = 4). Up to conjugation this covers all commuting nilpotent pairs. Step 3's proof does not depend on the field, so these tests apply.
  - Largest pair excess: 1.
  - Largest triple excess: 3.
  - Both bounds are reached, so they are sharp. Example with d = 3: N = E13, M = E12 gives l_a = l_b = l_c = 2, sum 6 = 3 + 3.
- **step3_rational.py (random).** 1000 random exact rational pairs with d <= 6, plus 4000 random chains (generic and special start vectors). Results:
  - every pairwise intersection <= 1;
  - dim(C_b ∩ (C_a + C_c)) <= 2;
  - dim(C_a + C_b + C_c) >= l_a + l_b + l_c - 3, with no failures.
- **step3_monomial.py (staircases).** All staircase modules k[x,y]/I with d <= 6, with linear mixing of x and y. The largest triple excess is only 2. Excess 3 needs non-cyclic modules.

## Remark 2: an explicit Z^2-action on R^6 (code/remark2.py)
- **Characters.** Take S = rho(1,1) = diag(sigma) and T = rho(1,0) = diag(tau), with rho(p,q) = T^(p-q) S^q. Each pair below is (sigma, tau):
  - x1 = (1, 1/2), on L_a and L_b
  - x2 = (2, 1), on L_b and L_c
  - x3 = (1, 1), on L_a and L_c
  - ya = (1, 3), on L_a
  - yb = (4, 2), on L_b
  - yc = (1/3, 1), on L_c
  - Here s = t = 1 and u = 2.
- **Start vectors and orbits.** a0 = (1,0,1,1,0,0), b0 = (1,1,0,0,1,0), c0 = (0,1,1,0,0,1). Put p_a_i = T^i a0, p_b_j = S^j b0, p_c_k = S^k c0.
- **Condition (i)** holds with multipliers 1, 2^(q-p) and 1 for the a, b and c families.
- **Condition (ii)** holds for all triples. Each family is the orbit of a diagonal map with three distinct positive eigenvalues on a 3-dimensional coordinate space, so the generalized Vandermonde determinant is nonzero. The exact check of 2040 triples found none in a 2-plane.
- **Sharpness.** This is exactly the triangle case of Step 4 with total 6 + 3 = 9. So Lemma Z's rank 5 is sharp for (i) and (ii).
- **Limit.** This says nothing about convex position or 2-faces in R^5.

## What I only read
Remark 3, and the reference to route C3 / P654 in Remark 2. I did not have P654.

Files: /home/claude/blitzB/B320/NOTES.md, /home/claude/blitzB/B320/REPORT.md, /home/claude/blitzB/B320/code/{step3_test.py, step3_rational.py, step3_monomial.py, remark2.py}.
