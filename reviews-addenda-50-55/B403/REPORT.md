# B403: cold reading of P882 (CERT2) and P883

## Verdict P882
No error in the certificate. All of (a), (b), (c) pass with programs written from the text only.
One case must be excluded in words (j = 0), see Repairs 1; without that exclusion one budget inequality of CERT2 is false.

(a) (P-price): 114 of 114 patterns impossible below their rho (104 with rho 1, 6 with rho 2, 4 with rho 3).
 CaDiCaL; final clause set and every "nobody else beyond" step repeated with Glucose, 114 of 114. No DRAT.
 Type table: 16,384 sign choices, 1,152 allowed, two separate computations give the same set.
 Sanity: rho + 1 is satisfiable for all 110 patterns with rho < 3. For the 95 patterns with <= 8 ring corners:
 without objects 95/95 satisfiable; without (V) 93/95 satisfiable (33 and 114 stay impossible); weaker objects 553 of 579 satisfiable.
 All models for <= 8 corners passed a separate direct evaluation (the 19 models with 9 corners were not re-evaluated).
 Real shapes: 2,040 parts of real stars (V 7 to 11), exact determinants: no clause violated, 3,434 learned facts all true.
 Only 8 of these parts had all border triangles clean, so this tests the rules, not the 114 patterns.
(b) Weights, exact fractions: al + be = c0/2 - eps exactly; six clean budgets hold, slacks 7.45e-6, 9e-7, 1.1e-6, 1.1e-6, 9e-7, 7e-7;
 unclean budgets hold for j = 1..4, least slack 9e-7 at (lambda_v = +, a = 1, j = 3, n = 0);
 side condition 598.024 >= 45; k = 4 least total 8.8608; eps/840 = 523987/16800000000 = 3.1190e-5, so 3.11e-5 is right for V >= 7.
 Lemma 1 and the counts of section 3: 60 random real shapes, V 6 to 10, all exact.
(c) (H): least total 5030/20000000 = 0.0002515 > 0, at k = 5, = G(OOPOQ). 3,172 states, fixed point in round 31 (0 new);
 a further complete pass with every state counted as new (211,508 combinations) adds nothing.
 Integer arithmetic, scale 20,000,000. Direct enumeration without states agrees for k = 5,6,7,8,9:
 0.0002515, 2.5484009, 0.0004104, 0.3331764, 0.2105901.
 All degrees: root the tree at a leaf tetrahedron; by induction on height every part below a glued triangle is dominated by a stored state
 (cost not larger, partial occurrences a subset), because the state set is closed under adding one tetrahedron.
 Leaving out one pattern: 10 runs finished their output, all go below 0 (1, 24, 33, 53, 101, 114, 139, 179, 230, 902); 10 others hit the 20 s limit.

## P881 with other data
Nothing in the proof uses the list or weights of CERT1. Used only: section 4 budgets, OM >= 0, al+be = c0/2-eps, side condition, eps <= 70,
rho <= 3, (P-price), (H). c0 < 0 is harmless (section 3 is an identity).

## Files
parse.py price.py sanity.py r9.py (a); typetab.py types.txt; budgets.py (b); compile.py dp.cpp dp2.cpp brute.cpp (c); shapes.py t_ident.py t_real.py;
t_missing.py t_s3.py t_circle.py (P883); logs price.*.log sanity.log dp_fix_full.log brute8.log brute9.log real1.log circle.log

## P883 table
| term | page says | verdict | reason |
|---|---|---|---|
| section 1, identity and price of a missing pair | M/4 per pair, 7.75V, 9/4, 3/4 of the even sum | CORRECT | algebra redone; needs D >= 0 (not said). 5,958 random shapes (5,508 with missing edges): identity, D >= 0, I <= 3M, E(sum i) <= M, final inequality, no failure |
| number of hole pairs, sum z, j | bounded, O(M+I) | CORRECT | exact: V(V-4)-2M+I; V(V-5)-2M+2I+4q; sum(j-2) = -2V+2I; 0 <= 2E3-n1 <= 2I (hand; same shapes). Paid with CERT2 only in halved units: at I = 3M, 35-18.75 = +16.25 per pair; in full units 17.5-18.75 = -1.25 |
| stars with both ends of a missing pair among named corners | cost O(1) each, number not bounded by M | CORRECT, wrong heading | S3 is a real family: V = 9, 12, 15 give M = V/3, t = V-3, sum of t = V(V-3)/3. Not a bounded term |
| length t of the circle of a new edge | unbounded | CORRECT, real family | S3 as above; both fans have an inner corner, so (H) says nothing |
| #(5) = #(positive corner x or y) on a clean circle | equality | CORRECT | t inner faces, each negative once; 5 gives 0, x or y gives 2, a_j gives 1. 41,578 circles: face rule; 19 clean circles with t = 4, 5: equality |
| w(Xb)+w(M)+2w(a1) | cost of one x element and one 5 | PARTLY | right only if v+yab is in the surface for the x element and both outer faces are in the surface for the 5 element; else h, b2, a2, bs, bi occur. Not said |
| displayed identity | exact if budgets are used up | CORRECT | needs exactly three tight budgets: (5) j=1, (5) j=2, (1) j=3. With slacks s1, s2, s3: left = right - (s1+s2+s3). CERT1 8.6e-6, CERT2 9.25e-6 |
| m + u = 4 + Xb + h + b2 + bs + bi | identity | CORRECT for clean stars only | each fan n1 - n3 = 2. False with OM triangles; with i inner corners n1 - n3 = 2 - 2i + 2 n0 (9,424 fans) |
| normal form m = 0 costs only 3 eps | free change | CLEAN STARS ONLY | cost is 3 eps + G(OOPOQ), not 3 eps. With one weight OM the unclean budget j = 3 fails by 0.791 for CERT2 |
| loss <= 3 eps X_c; X_c <= V^2/3 | unbounded, borderline | ONLY ASSERTED | X_c <= V^2/3 + small is right. No star inequality for fans with inner corners is proved, so no loss bound. No family with many CLEAN costly elements and small M is given; in S3 the x elements have a negative surface face, so they are not clean. Small clean circles with costly elements do exist |
| share bound gives delta eps V^2 | about | CONDITIONAL | also needs delta > G/(3 eps+G): 2.3% CERT1, 0.32% CERT2; and all in halved units, so the constant is halved |
| section 4: OOPOQ is the least star | yes; P707 no | CORRECT for CERT2 | least total = G(OOPOQ) = 0.0002515; P707: F(OOPOQ) = 0.2, least 0.1. CERT1 not checked |
