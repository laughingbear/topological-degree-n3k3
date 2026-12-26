# REPORT, cold reader round 2 (2026-12-25)
"Derived" = I redid the argument by hand. "Tested" = own exact integer programs (a.cpp, b.cpp, cd.py, const.py). Tests are evidence, not proof.
**Result: no wrong statement, no gap, no counterexample. All of A, B, C, D, E and the table stand. Repairs are wording only.**

## Theorem A
| Step | Verdict | How |
|---|---|---|
| Tool 1, (1), W_e independent of u | CORRECT | derived; tested, all faces, 5 u each (u, -u, 3 more) |
| links of non-convex spheres | CORRECT | derived: boundary of the facet chain is 0, so each link chain is a cycle; codim-2 links are circles |
| S_m independent of u, S_m = S_(n-m) | CORRECT | derived, tested |
| Tool 2, p_e >= 1, p_e = 0, link a triangle | CORRECT | derived, tested (equality occurs often) |
| mean over u and -u, g, mu, max g on 1..n-1 = g(1) | CORRECT | derived; constants checked n = 3..299 |
| equation before (2); (2) | CORRECT | derived, tested separately |
| n = 3, 4 (g(1) <= A); n >= 5 (g(1)-A = mu-(n-1)/2 >= 0) | CORRECT | derived |
| 2d <= p | CORRECT | derived, tested |
| (A1) | CORRECT | derived; attacked by search |
| G = sum h_i binom(n-i,2) = sum h_i g(i) >= mu F | CORRECT | derived (f_(j-1) = sum binom(n-i,j-i) h_i, j = n-2), tested |
| (A2), closed formula, six values | CORRECT | derived; n = 3..299. In fact strict: h_0 = 1 and g(0) > mu |
| (A3), coefficients >= 0, monotone, three closed forms | CORRECT, given Stanley's theorem (quoted) | derived; needs V >= n+1 stated |
| d < 0, vectors not in general position | CORRECT | derived (reflection; small move) |
Never below a known degree: A3 >= known maxima at V = n+1..n+4 for n = 3..59.
(A1) is attained for n = 3 (V = 4, 8, 12), and floor((3V-8)/4) was reached for every V = 4..14.
Smallest slack F/2 - G/(4B_n) - |d| found: n=3: 0; n=4: 1/4; n=5: 1/3; n=6: 3/4; n=7: 17/15; n=8: 3/2. For n >= 4 it is always the simplex with |d| = 1. See the logs c*.txt, e*.txt for each V.

## B, C, D, E, table
All CORRECT (steps in the final answer). Programs: b.cpp, cd.py.

## Not checked by me
Stanley's upper bound theorem, h_i >= 0 for spheres, the "used as known" values of the table, Bihan's bound: quoted results. Non-PL spheres and n >= 9 only by hand.

## Details for B, C, D, E, table
B: Step 1 (three sums, W) / Step 2 (Q_v, border and inner walls, sign s_(v+x), Lemmas 1 and 2) / Step 3 (table of c, three equations, H) / Step 4 (|N_v|, N, I <= 5M) / Step 5: each CORRECT, derived. b.cpp: 6,443 exact checks, V = 7..11, 0..12 missing edges, max |d| 1, 3, 4, 6, 7. Some missing edges return for exactly 5 corners. Smallest slack 1.5625 (V = 7, |d| = 1; bound 41/16).
C: construction / Step 1 / Step 2 / Step 3 (link, L, steps, extra full turns, h = b) / Step 4 / monotone c5 / Remark (asymptotic): each CORRECT, derived. cd.py C: 12 pairs (m,n) from (5,0) to (15,2) incl. (5,5), (7,7): closed coherently oriented surface, Euler number 2, formula for |d| right for 2 to 4 random u; the change at each later subdivision is as stated (first one in the list not printed; shown for V < 26). Exact convex coordinates: (5,1), (5,2), (7,1), every facet supporting.
D: Gale types / orientation / determinant / coordinates of u / counts: each CORRECT, derived; cd.py D: n = 2..8, 2 or 3 values of V each, u of the text and two random u.
E: CORRECT, derived (rank 6 also for n = 2), no program. Table: 1,1,3,4,8 follow (N=10 through D(5,4) = D(4,5)).

## Misleading wording
1. A3 does not say V >= n+1.
2. A2 is strict; say so. A1 is not strict for n = 3.
3. In C and E the letter n is not the dimension, but it is in A and D; M is "missing edges" in B and "m+n" in C. Rename.
4. A holds for all triangulated spheres; B only for surfaces of convex shapes (step 2 needs hulls). Say this next to the comparison.
5. Table: N counts monomials, V counts corners. State the relation; Theorem B speaks about V corners.
6. D: "share of F" means share of F(C(V,n)). "Order exactly V^r" needs one more line for the other parity of V: stack one corner on a facet with its vector inside that cone.
7. "1/7 is the best this family gives": as a limit for large V.
8. "Bihan gives 1/2" is a limit statement; |d| < F/2 together with F <= (V-3)(V-4).
9. C, Step 3: "sign of a facet (i',i'',g,g+)" means the facet with a added; for b the sign rule is reversed (said only at the end).

## NOTE (second job: NOTE.tex of 23:02, read line by line; line numbers of NOTE.tex)
**No false theorem, no wrong number in Table 1. One proof sentence must be changed (Lemma 5: "face"); one table entry has the wrong source (Bihan row, N=7); the rest is wording.**
1. L99, strictness for n >= 4: CORRECT, complete. p=0 would give d <= -1 (u inside a facet cone). u with m_u(t)=1 is an open set, so generic u exists. sum w_e and the S_m do not depend on u, so one u is enough. g_1 > mu iff r >= 2. For n >= 5 only a non-strict inequality is added after (2). Fails for n=3 as it must (g_1 = mu, slack 0 at V=4,8,12). Own test strict.cpp: ~109,000 maps n=4..8, no exception; my slacks are all > 0 for n >= 4 (min 1/4, 1/3, 3/4, 17/15, 3/2).
2. L120, Lemma 5: REPAIR NEEDED. "Let g be a face with j<=2 vertices": if read as face of P, the counts 5,1,0,.. and 10,4,1,.. at L126 are wrong, since T may contain pairs that are not edges of P. Write: "Let g be a set of j <= 2 vertices other than v (not necessarily a face of P)".
3. L161, Bihan row, N=7: (B2) needs k >= 2, here k=1. The value 1 is (B3). Other entries 3,6,17,27,35 right.
4. L25: "the largest degree grows like cN^2" assumes a limit exists. Say "all limit points of (largest degree)/N^2 lie in [1/7, 5/16]".
5. L60: Theorem 3 has only V=7s+3. Add: "max D(5,.) does not decrease (add a monomial in the interior of P)".
6. L181: "best possible ... not for n=5 (Theorem 2)" is true only for the factor of M(5,N) as N -> infinity; Theorem 2 does not bound |d|/f for each K. Say so.
7. L142: "just outside P" -> "just outside the middle of tau (beyond exactly the facets that contain tau)".
8. L147: "the signs of facets agree with the orientation" and "Its facet ... is positive" are true, but the reason was cut; the sign of w_tau hangs on it. "Its" is unclear.
9. L108: "general position" is not defined in the note.
10. L155: follows, with k=0 (N=n+1, max 1) added for every n.
11. L78: links in non-PL spheres: one bracket is missing.
12. L22, L187: what the readers tested.
Matrix (note6.py): 462+462 minors nonzero (smallest absolute value 1086120 and 4074010), 11 vertices, 50 facets, f-vector (11,52,118,125,50), degree of absolute value 10 for 12 random u. All correct.
