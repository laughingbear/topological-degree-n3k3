# Review B201: four older items still marked UNREVIEWED (rounds 1 to 5)

## 1. Summary
I checked four groups of claims: (1) joins of two polygons, |deg| <= mn/4 <= V^2/16 with a family reaching V^2/16 - O(V) (ledger L2, P647
section 5, joins-note.md); (2) maps where all tetrahedra have one sign: the slack identity 3F/2 - 4deg = X + V/2 + sum(delta - 1)/2, the three
rank-3 limit types, and |deg| <= V^2/8 + E_odd/8 (R5, P649 part A2 and B126 section 7); (3) bipyramid facets are o(V^2) under (LOW*), the
two-middles lemma, and "no smooth web" (R9, L29, P654); (4) the hand proof that (LAB) is false (P665 section 3). I derived every proof again
line by line and tested every number with my own exact code (integers and fractions; written before reading any author file). **Bottom line: all
four hold.** No claim is wrong. Repairs are small: Claim 1 depends on the exact hypotheses of the Lean `linking_bound` statement, which I could not
see. Claim 2 needs "E_odd" defined as the edges with an odd number of positive tetrahedra (for same-sign maps, the edges of odd degree). Claim 3
(R9) should cite ledger L13 + L19 in place of the unreviewed "Theorem 1(d) of route B2". One side result: my own join family gives |deg| =
k(4k - 1) = V^2/16 - V/8. That beats the claimed V^2/16 - V/4. At V = 16 it gives 14 on the 8x8 join, above the "best known 12" in
joins-note section 4.

## 2. Verdict table
| claim | where | verdict | derived / read / recomputed | one-line reason |
|---|---|---|---|---|
| 1a. join degree = sum_ij cov(alpha_i, alpha_(i+1), beta_j, beta_(j+1); z), so the L1 bound gives abs deg <= mn/4 <= V^2/16 | P647 s5, L2 | CORRECT (conditional on L1) | derived; L1/Lean statement READ ONLY | facets and coherent orientation of the join derived (telescoping) and checked by own hull; mn <= V^2/4 |
| 1b. disjointness of A and -B | P647 s5 | CORRECT | derived | a common point is a nonnegative relation on one facet, i.e. g = 0 there |
| 1c. family with deg = V^2/16 - O(V) | P647 s5 | REPRODUCED (own family, better O(V)) | recomputed | own quadrilateral/n-gon pair with lk = n - 1, wound k times: k(4k-1) at V = 8..40, exact |
| 2a. slack identity (same sign) | P649 A2 Cor 2 | CORRECT; REPRODUCED | derived (incl. the Theorem M identities, from scratch); recomputed | pointwise counting shows sum_v w_v - 4deg = sum_t D_t exactly; tests on 11 shapes + torus maps V = 7..13 |
| 2b. three limit types A, B, C | P649 A2 Lemma 3 (+ Lemma 1) | CORRECT; FLOAT-confirmed | derived; Monte Carlo | Cramer + dominated convergence; all six eps limits recomputed from Lemma 1(ii) |
| 2c. abs deg <= V^2/8 + E_odd/8 | B126 s7.3 | CORRECT WITH REPAIR (wording) | derived; recomputed | from w_e <= floor((pos_e-1)/2), X >= 0, D_t < 1/2; E_odd must be edges with pos_e odd (neg_e for deg < 0) |
| 3a. bipyramid facets o(V^2) under (LOW*) | P654 C3 Prop 1, R9 | CORRECT WITH REPAIR (citation) | derived; mechanism recomputed | perturbation picks the 3-tetrahedra triangulation for >= N/2 bipyramids, giving degree-3 edges; use L13 + L19 for the final count |
| 3b. two-middles lemma | P654 A3 Thm 6, L29 | CORRECT; REPRODUCED on an example | derived; recomputed | the four sign relations force a cyclic angular order; exact test 0/1200 failures, controls pass |
| 3c. no smooth web | P654 A3 Thm 8, L29 | CORRECT (under H1 to H3) | derived | x lands in span(a^,a^',b^) and in span(b^,b^',a^), whose intersection is span(a^,b^) |
| 4. (LAB) is false | P665 s3 | CORRECT; example REPRODUCED | derived; recomputed | Step 1 functional, Step 2 label count, Step 3 random-permutation expansion all re-derived; all claimed faces exact up to n = 124 |

## 3. Details

### Claim 1 (joins)
*Derived.* The free sum of an m-gon and an n-gon has facets {a_i, a_(i+1), b_j, b_(j+1)}. The boundary of sum_ij [a_i a_(i+1) b_j b_(j+1)] is
zero: the four boundary terms telescope in i and in j. So these ordered tuples are coherently oriented, and the facet formula reads, up to one global sign,
deg = sum_ij cov(alpha_i, alpha_(i+1), beta_j, beta_(j+1); z). This is exactly a sum of the shape bounded by L1 (abs lk(P, -Q) <= LL'/4).
Disjointness: s alpha_i + t alpha_(i+1) = -(u beta_j + v beta_(j+1)) with nonnegative, nontrivial coefficients would put 0 into the cone of a facet, so g = 0 on that
facet. That is excluded, and the antipodal case is excluded the same way. mn <= V^2/4.
*Gap or condition.* I could not read the Lean statement. If `linking_bound` needs general position of all m + n vectors, and not only "no nonnegative relation
on a cell": perturb C slightly. The degree does not change while g stays nonzero on the boundary (MY repair, one line).
*Recomputed.* Own brute-force hulls of free sums (3,3) to (12,12): the facet sets are exactly the join cells, coherent, one orientation sign. 297 random joins
(straight polygons in R^3 lifted by x -> (x, 1), beta = -(y, 1)): the degree is the same at 3 directions, abs deg = abs lk (signed crossings in an
exact shear projection), abs deg <= mn/4, 0 failures. **Family (my own):** A0 = (-4,0,0), (4,0,0), (0,4,1), (0,-4,1) (a skew quadrilateral whose
projection is a bow tie with lobes of winding +1 and -1). B = n-gon with corners (c_k, c_k, -+H), c_k = (-1)^(k+1) 2k, H = 100n. The join degree
is exactly -(n-1), n = 4..16. Winding A0 k times (copies shifted by small integer vectors) with n = 4k gives abs deg = k(4k-1) = V^2/16 - V/8 for
V = 8, 16, 24, 32, 40 (3, 14, 33, 60, 95), at 2 or 3 directions. For V = 8 and 16 I also ran it through my own hull of the free sum.
I did not have A41 Prop 41.2 (the claimed k(n-2) family), so I did not rebuild that one. Mine is stronger by V/8.
*Side finding.* 14 at V = 16 (8x8 join) is above joins-note section 4's "best join known 12" at V = 16 (proved bound 16). That table is out of date.

### Claim 2 (same-sign maps)
*Derived, from scratch.* At one generic u, take a tetrahedron with negative coefficient set S. The number of corners whose three partners are positive is
4[|S| = 0] + [|S| = 1]. The number of edges whose two partners are positive, minus that number of corners, is 2, 2, 1, 0, 0 for |S| = 0..4.
Summed with the signs s_t this gives 4deg = sum_v w_v - X + Y (X, Y = sum of D_t over positive / negative tetrahedra). It also gives sum_e w_e - sum_v w_v = p - q:
the average of the second count is sum_S O_S = 1. For same-sign maps, X = sum_v w_v - 4deg is an integer and equals sum_t D_t exactly.
Lemma 1 (i), (ii) are right. So delta_e = m_e - 2w_e = sum eps_e(t) >= 1, with the parity of m_e. With E = F + V and sum m_e = 6F the slack identity follows. Lemma 3:
Cramer's rule (numerators tend to <u,n> kappa lambda_i, denominators to 0 with a fixed sign on a subsequence) and dominated convergence. Types A, B, C, and all
six limiting eps of each type, recomputed from Lemma 1(ii). Odd-edge bound: w_e <= floor((pos_e - 1)/2), X >= 0, and D_t < 1/2 (since 1 = 2O_0 + 2D + pairs
and O_0 > 0). Together they give 4deg < 2F - E/2 - E+even/2 - q/2 = F - V + E+odd/2 - q/2, so deg < V^2/8 - 5V/8 + E+odd/8.
*Repair (wording).* E_odd = edges with pos_e odd (use neg_e when deg < 0). The bound holds for every sign pattern, not only for same-sign maps.
*Recomputed.* 440 random mixed-sign maps on 11 own shapes (cyclic V = 6..10, random polytopes V = 8..11, joins 4x4, 3x5): deg, w_v and w_e do not depend
on z, sum w_e - sum w_v = p - q, the edge bounds, the Mpar closed form, and both odd-edge bounds all hold, 0 failures. Same-sign maps: identity maps on all 11
shapes, and torus maps on C(V,4) with degree D(V) for V = 7..13 (3, 3, 6, 6, 10, 10, 15). The slack identity is exact, and X = (V-3)/2 for odd V
(as the page says) and V - 4 for even V. FLOAT: Lemma 1 to 0.004, and the type A, B, C limits with error O(eta).

### Claim 3 (P654)
*R9, Prop 1, derived.* Move the corners to x + eps w(x). Every new facet lies in a face of P. Inside a facet Q the heights <n_Q, w> choose a regular triangulation
(the leading term of the 5x5 determinant is eps times the height determinant). A bipyramid has exactly two triangulations, and the choice is odd in w, so
one of w, -w triangulates at least N/2 bipyramids round uv. The segment uv meets the relative interior of Q, so every facet at uv lies in Q: the degree is 3,
and different Q give different edges. *Repair (citation).* The page ends with "Theorem 1(d) of route B2", which I cannot see. Ledger L13 (beta <= 27 T_D + 990F/D)
and L19 (T_D <= (3D - 5) lambda) give the same: limsup N/V^2 <= 990/D for every D under (LOW*). Exact test: 21 polytopes with a bipyramid facet, perturbed
by +w and -w. Exactly one of the two had uv with 3 facets, all inside Q.
*Two-middles, derived.* chi(a(s), b(t), x, a(s_e), b(t_f)) = -sign((s_e - s)(t_f - t) K0), a fixed global sign (the page omits it; harmless).
Four quotient vectors with det(u-,w-) = det(u+,w+) = -det(u-,w+) = -det(u+,w-) cannot lie in an open half-plane (cyclic order). Exact test on
a(s) = (s, s^2, s^3, 0), b(t) = (0, 1, t, t^2), x0 = (0,0,0,1): 0 of 1200 two-middle triangles pass, while 82 to 98 of 400 controls pass.
*No smooth web, derived* (see NOTES.md for each line). It uses (H2) at every point, C^3 curves, interior parameters. The degenerate case without (H2) is an
open gap, as the page says.

### Claim 4 ((LAB) is false)
Derived all three steps (see NOTES.md). The only care points are the order of constants (C, then k) and the size estimates in Step 1: the a_l other than
a_i, a_(i+1) drop by d^2 (1 - O(1/C)). Both are fine. Recomputed: all claimed faces at (k, m) = (10,2) to (100,12), up to 2376 triangles at n = 124.
The face test agrees with my brute-force facets at n = 14 and 26. The Step 2 inequality held on 600 random partitions. Step 3 exhaustively at
k = 12, 16, 20: min cut(G) = 1 for pi = identity against 3, 4, 6 for random pi.

## 4. Not checked
- The Lean statement of `linking_bound` (L1) and A41 Prop 41.2 (not in my folder). DeTurck-Gluck and the other literature in joins-note (no outreach).
- B2's Theorem 1(d) (replaced by L13 + L19, which the ledger lists as proved). Erickson's open question (literature).
- P649 A2's table rows for the stored records, the 600-cell, covers, Propositions 4 and 5; the A3 jet enumeration (jet.py) and the solver runs; P654's other routes
  (C4, A3 Lemmas 0 to 5 beyond what I used, Cor 7), C3 Props 2 and 3.
- P665: the annealing / hyperplane minima (upper bounds only), the FLOAT eigenvalue estimate, (LAB-low), (W1), and the B5/E5 statements.
- The joins-note Parts B and C (cyclic plus one corner, two-ring search). They were not among my claims.
- Authors' code: none for these claims in my folder (round1-E is route E of round 1, sewn shapes).

## 5. Files (all in /home/claude/rv/B201)
- code/lib.py: exact determinants (Bareiss), brute-force hull, orientation, degree, w_v and w_e.
- code/joins.py (+ joins_big.py): Claim 1 → logs/joins.log, logs/joins_big.log. Run: `cd code; python3 joins.py; python3 joins_big.py` (about 3 s).
- code/claim2.py, code/torus_maps.py: Claim 2 exact → logs/claim2.log, logs/torus_maps.log (about 15 s; samesign_*.json are the climbed maps).
- code/claim2_float.py, code/lemma3_more.py: Claim 2 FLOAT → logs/claim2_float.log, logs/lemma3_more.log (needs numpy).
- code/bipyr.py, code/twomiddles.py: Claim 3 → logs/bipyr.log, logs/twomiddles.log.
- code/lab.py, code/lab2.py: Claim 4 → logs/lab.log, logs/lab2.log (about 20 s).
- NOTES.md (per-claim notes), REPORT.md (this file).
