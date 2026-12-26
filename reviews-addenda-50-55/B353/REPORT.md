**VERDICT: Theorem 43 CORRECT. My own program, written from the text only, also finds the rules contradictory. No counterexample, no gap; four small additions to the wording. Corollaries (a), (b), (d) CORRECT; (c) CORRECT, conditional on two quoted theorems.**
# REPORT B353 (second cold reader, 2026-12-25)
The author's programs in h12-prover/code were not opened; from that folder I read only the control tracks out/s33_*, s34_*. B352 not looked at.

## 1. Steps 1 to 4 by hand
- **Step 1: CORRECT.** y.p = p(v) - f(v), y.q = q(v) - g(v), y.hub + h = h_y - f(v) - t_y g(v) = -F_y(v): 0 at the member's hub, > 0 at the others. The hub sign is right.
- **Step 2: CORRECT.** p' + t q' > 0, so v1 can be solved from p + t q = h after a small move; all other conditions are strict. The three kinds of zero determinants come from three subspaces (y4 = 0, y3 = 0, y1 = y2 = 0). Exact random (+) rays show that no other determinant is identically 0: 286 of 2380 for 4 x 3. Different t's are needed, and are given.
- **Step 3: CORRECT.** (S) is the three-term Pluecker relation. When one term is identically 0, the other two must have opposite signs; two zero terms force the third. With exactly the determinants with three or four axes known (37), 2057 remain, as claimed. (Determinants with E1, E2 and rays of two kinds also have a known sign; not using this is allowed.)
- **Step 4: CORRECT.** D^s is Cramer's dependency. Put b(i,j) = (-1)^(i+j) det(E-i-j) for places i < j, and b(j,i) = -b(i,j). Then D^i(r) = -(-1)^i b(i,r), and the triple identity is b(j,k)b(i,.) - b(i,k)b(j,.) + b(i,j)b(k,.) = 0. The sum over r in E uses only y_m.r + h_r >= 0, with equality for r in m. So a member may have only one or two (or none) of its rays in E.
- **Additions to the wording.** (i) The three weights must be non-zero. (ii) E contains no axes, because axes have no height. (iii) "One number is > 0" holds automatically after step 2 if one determinant among these numbers is not identically 0. (iv) If the common sign of the weights is -, the sum is still 0 (multiply by -1).

## 2. Step 5 with my own program (core.py, run.py): CORRECT
Method: all (S) clauses, ALL pair rules, then triple rules added in rounds. In each round every (E; s1,s2,s3), both signs and all member triples are tested against the pattern found; broken cases are added.

| case | unknown | (S) clauses | pair clauses | triple clauses added | answer |
|---|---|---|---|---|---|
| **4 x 3, signs (+)** | 2057 | 2,114,936 | 412 (all) | 3600, 17 rounds | **contradictory** |
| without (p0,q0,x0) | 2057 | same | 330 (all) | 3360, 26 rounds | contradictory |
| without (p3,q5,x2) | 2057 | same | 330 (all) | 3216, 23 rounds | contradictory |
| 3 x 3, signs (+) | 1144 | 799,430 | 202 | 152, 3 rounds | solution, breaks no rule |
| 4 x 3, signs of p', p'', q', q'' free | 2077 | 2,148,200 | 412 | 0 | solution, breaks no rule |
| 3 x 4, signs (+) (extra) | 1968 | not noted | 412 | 288, 2 rounds | solution, breaks no rule |

- The numbers 2057 and 2,114,936 agree with the claim. (S) with (+) alone has a solution. (S) + all pair rules has one; (S) + my triple rules without pair rules has one too. So both kinds of rule are used in my clause set.
- The final 4 x 3 clause set is contradictory for cadical 1.5.3, cadical 1.9.5, glucose4 and minisat22. The glucose4 proof was checked by my own small checker (rup.cpp, unit propagation only): empty clause after 687 lemmas.
- My triple rules differ from the author's 2,647 choices (his 77,368 clauses). His list was not checked one by one, and need not be for the theorem.

## 3. Controls (exact fractions, own member test; ctl.py, perm.py, rnd.py)
- **Real 3 x 3 tracks:** TRACK33 and the six s33 files have 9 of 9 members, also after a small move; no wrong constant, no broken pair or triple rule. *Note:* in the s33_021 and s33_102 files the hubs are stored in another order; the file name gives the permutation. Read in file order they show only 5 to 7 members.
- **cert_diag_4_3:** exact 4 x 3 track, 12 of 12 members, with F = f + (t/s) g - h/s. After a small move it breaks no (S), pair or triple rule once the signs of p', p'', q', q'' are free. So signs (+) are really needed.
- **4 x 3 with 11 members (m43_1, 2, 5, 12) and 10 (m43_11, 13):** no rule is broken by the true members. If all 12 are claimed, each file breaks 4 to 7 pair clauses and 27 to 99 triple uses. The rules are neither too strong nor empty.
- **Random test:** 374 random configurations (with and without (+), any index pattern, 2,966 true members): 0 violations of any pair or triple rule. After adding one false member, a rule breaks in 316 of 374.

## 4. Corollaries
- **(a) CORRECT.** Deleting pieces or hubs keeps strict members and signs.
- **(b) CORRECT.** m43_1 has signs (+), t > 0 and different, and exactly 11 of the 12 track members in exact arithmetic.
- **(c) CORRECT, conditional.**
  - *Bound g(m,m) <= m^2 - floor(m/4) floor(m/3):* follows from Theorem 43 alone. Disjoint 4 x 3 windows each miss a member.
  - *g(m,m) = o(m^2) in signs (+):* follows with Furstenberg-Katznelson (quoted). A homothetic 4 x 3 copy inside the index set is a full track, because the q-index k + x is respected.
  - *o(m^2) for tracks in all of (PP):* also needs Theorem R (P829, reader B348). I read its proof and found no error, but did not test it. Its parts keep the index pattern, and g_PP(m,m) <= (4K+4)^2 g(m,m) + 2n^2/K + 2n with n = 2m-1; take m large first, then K large.
  - *Exchanging f and g* (v2 -> -v2, t -> 1/t, h -> h/t) keeps signs (+), so tracks with the long group on the p side are covered.
- **(d) CORRECT, and important.** Nothing follows for families without the track's index pattern, so not (LIN), (PP) or (LOW*), and no rate m^(2-d). Also not given: 3 x 4 tracks. My rules have a solution there, which decides nothing about existence. Full 4 x 3 tracks outside signs (+) exist; there only the o(m^2) statement holds.

## 5. Not checked
The author's certificate files; the remark on P822's rays (n = 2 rules hold, 368 broken with n = 3); the theorem of Furstenberg and Katznelson; the proof of B351 beyond the parts used in (c). No human has read this.

Files: core.py (rules), run.py (rounds), dump.py + rup.cpp (second solvers, proof check), ctl.py, ctl_lib.py, perm.py, rnd.py (controls), *.log, rules_*.pkl (clauses used).
