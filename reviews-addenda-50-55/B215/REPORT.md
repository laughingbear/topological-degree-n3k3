# REPORT of reader B215: cold review of the computer part of B203's IDEAS (sections 2, 4, 5), 2026-12-25

Cold review. I wrote none of B203's programs. All programs named "mine" are in /home/claude/solve/rv/B215/. I wrote them after reading
B203's code (that was step 1), from the definitions in IDEAS.md sections 2 and 4, without copying any of it; B203's builder is run only to
compare clause files and as a second point model for my facts.
The mathematics of sections 2 and 3 (that the rules hold together at almost every star, the block rule, the counts) is B214's task;
I used it only as the statement of what the programs must encode.

## 1. Verdicts
| item | verdict | reason in one line |
|---|---|---|
| 1a. cegar9.py / cegar9s.py: unknowns, 3-term relations (points rank 5, vectors rank 4), 3\|3 | **CORRECT** | re-derived by hand; every one of the ~950,000 base clauses follows from my own encoding and every one of mine follows from theirs (checked for two words) |
| 1b. k tetrahedra at pq; marks with shadow pictures and full five-sets | **CORRECT** | shadow split {w, end, c_i} \| {other end, c_(i-1), c_(i+1)} re-derived; "full" follows from rule (i) on 3 surface tetrahedra and rule (ii) on the hole pair (c_i, p q c_(i-1) c_(i+1)) |
| 1c. rules (i) to (iv), on which 4-sets and corners | **CORRECT** | exactly section 2: every 4-set of the star that holds p or q, both sides; (i), (ii), (iii) for the named corners beyond T, (iv) for g only; signs of lambda, pattern (1), product rule and parity re-derived |
| 1d. "forced side" with the extra corner r | **CORRECT** | the r-model holds only true conditions on points (3-term, 3\|3, facets at pq, shadow pictures), so "no solution with r on that side" is a valid fact; the learned clause core -> H is right |
| 1e. fan theorem | **CORRECT** | hand proof below; also true on 20,764 fan clauses of real stars |
| 1f. corner g; parity never for a corner of the star | **CORRECT** | parity is used only with g (cegar9: corners n..N-1; second.py: corner 0); no other parity-type condition anywhere |
| 1g. other wrong switches; conditions not justified by section 2 | **none found** | only harmless things: tautological or doubled literals in many clauses, O marks impose nothing (a relaxation), the mirror unit is valid |
| 1h. second.py | **CORRECT** | other encoding, other point order, other solver, same model; it is an independent check of the CODE, not of the MODEL (same conditions, B203's own facts) |
| 2a. my program: the nine degree-9 words of claim 1 | **CONFIRMED: all nine IMPOSSIBLE** | my model, no mirror fixing, my own learned facts; final files and all facts DRAT-VERIFIED |
| 2b. controls OOOOO, OOOOOPQ, OOOOOOOO | **CONFIRMED POSSIBLE** | my program; also my rerun of second.py (SOLUTION EXISTS for all three) |
| 2c. difference between my model and theirs | **does not matter** | same conditions; I do not fix the mirror, list clauses by testing all sign choices, learn all broken forced sides per round, use other solvers; the base models are logically equivalent |
| 3a. the nine DRAT proofs | **CORRECT** | the proof files are not in work/; regenerated with CaDiCaL from the nine clause files and checked with drat-trim: 9/9 VERIFIED, same core counts as drat.txt |
| 3b. the clause files mean what is claimed | **CORRECT** | each cert file = cegar9s builder for that word + one clause per line of the facts file, exactly (9/9); all 1,531 learned facts are valid in my point model (checked by solver and by one DRAT certificate per word) |
| 4. validation on real shapes | **CORRECT** | validate.py, wordtest.py, cyctest.py reproduce the stated numbers exactly; my own tests on real stars (point clauses, fans, rule clauses, forced sides, learned facts) all right |
| 5. the 44 words of claim 2 (all of them, not a sample) | **CONFIRMED: all 44 IMPOSSIBLE** | my program, own facts; every final file and every facts file DRAT-VERIFIED |
| 5b. which rules the nine words need (IDEAS 6, attack point 2) | **less than IDEAS says** | all nine stay impossible with rules (iii), (iv) only at levels 0 and 1 (= P692 Theorem C); with (i), (ii) alone all nine are possible; claim 2 does need level >= 2 (OOOPQ) |
| 6. "degrees 4 and 6 are impossible altogether" (IDEAS section 3) | **CORRECT, but was not documented** | no file in work/; OOOO and OOOOOO are impossible already before any learning, in my program (DRAT-VERIFIED) and in cegar9.py; this covers all 10 words of degree 4 and 6 with psi >= 0 |
| 7. the table of section 5 as written | **CORRECT WITH REPAIR** | four places name files that do not hold the result (OPQPQPQPQ, controls, degree 12, cert1.txt); all results hold on rerun; wording in 2.7 |

**In one sentence:** I found no error in the programs. The computer statement "the nine words of claim 1 and the 44 words of claim 2 are
impossible in the sign model with the rules of section 2" is right; for the nine words it is now certified twice, with two independent clause
builders, each with its own learned facts, every learned fact and every final clause file checked by DRAT; the 44 words are certified in my chain.
Moreover the nine words need only the rules of P692 Theorem C (levels 0 and 1), not Theorem D. Whether the rules may all be imposed together
at one star with one g (section 2) is mathematics and is not settled by any program.

## 2. Arguments

### 2.1 What the programs encode (re-derived, both programs)
Labels in cegar9: p = 0, q = 1, c_i = 2 + i, g = k + 2 (and r = k + 2 in the second model). chi = orientation of 5 points, phi = sign of the
determinant of 4 vectors. Both are alternating; lit() multiplies by the sign of the sorting permutation (checked: perm_sign counts inversions).
- **3-term relations.** For an (r-2)-set A and b1<b2<b3<b4 outside A the three products [Ab1b2][Ab3b4], -[Ab1b3][Ab2b4], [Ab1b4][Ab2b3]
  are not all equal (Pluecker relation of the 2x2 form det(A, x, y)). gp() forbids "all three = want" for want = +1, -1 by 8 clauses each.
  Right for rank 5 (points) and rank 4 (vectors).
- **3|3.** Radon coefficient of S[i] in a 6-set S = (-1)^i chi(S - S[i]) (Cramer). "Among any 4 of the 6, not all +, not all -" gives exactly 3|3. Right.
- **Facets at pq.** All other points on one side of p q c_i c_(i+1). Right.
- **Shadow picture.** In conv{a,b,x,y,z,w} with ab of degree 3 and link xyz in the whole shape, the three tetrahedra at ab stay facets, so ab
  has degree 3 there, which for 6 points in convex position means a, b on one side: split {a,b,w}|{x,y,z}. Encoded for every further point w. Right.
- **Sign of a tetrahedron, lambda.** "T positive" = chi(inner point, T)·phi(T) = +1; lambda_i(S) = chi(i, S-i)·phi(S-i) = sign of the face
  opposite i with its orientation as boundary of S. This is the convention in which the radial map C_v = v - w has all tetrahedra positive,
  and it agrees with P692 (T2), (T4): T is negative on P - v exactly if lambda_v > 0. All rules use this one convention, so even a global sign
  error would be harmless (reflecting the vectors turns it into the right one); a mixed convention would not be, and there is none.
- **Pattern (5) or (1):** all five positive, or exactly one positive and lambda of the special corner negative. **Product rule:** odd number positive.
- **Parity (iv):** coefficient j of C_g in the basis T has sign phi(T with g at place j)·phi(T); "T positive on the smaller shape" (inner side -sg)
  is phi(T) = -sg; the clause "product of the five phi = -sg" is exactly "positive iff even number of negative coefficients". Right.
- **H(T, side):** "this side of T holds no further corner". H is forced only by the fan clauses and by learned clauses; it implies: g not on that
  side; if no star corner is there, T is positive (rule (i)); for every star corner b there, the product rule for b + T (rule (iii) at level L =
  number of star corners there); if b is alone there, pattern (5)/(1) with b special (rule (ii)); parity of T for g (rule (iv)). T runs over all
  4-sets of the star that contain p or q, i.e. exactly the "facts" of section 2.
- **Full five-set of a mark** (edge p c_i of degree 3): S = {c_i, p, q, c_(i-1), c_(i+1)}. Three faces of S are surface tetrahedra of the shape
  (p q c_(i-1) c_i, p q c_i c_(i+1), p c_(i-1) c_i c_(i+1)) with the fifth corner on their inner side, so rule (i) makes their lambdas +.
  The shadow picture shows that c_i is the only corner beyond p q c_(i-1) c_(i+1), so (c_i, p q c_(i-1) c_(i+1)) is a hole pair; with three
  positive lambdas, pattern (1) is impossible and rule (ii) gives pattern (5). So "full" is justified by (i) and (ii) on facts of the star.
- **Fan theorem (hand proof).** Let T = q + three link corners with p the only star corner beyond it. Then T is a hole tetrahedron at p of the
  hull of the star, so its triangle lies in D_star = link of q in the hole ball of p (hull of the star). D_star is a disk with boundary
  c_1..c_k and all its corners on the boundary, so it has k - 2 triangles. In the whole shape, the link D of q in the hole ball of p is a disk
  with the same boundary; an inner corner w of D would make qw an edge inside the hole ball, i.e. not an edge of the shape. With all edges
  present D has no inner corner, so k - 2 triangles, all on the corners c_i; each is a hole triangle of the star too, so D = D_star. So only p
  lies beyond T in the whole shape: H. (Needs only that q is joined to all corners of the link of p.)
- **Forced step.** The r-model is the points part of the main model with r in place of g; it is a relaxation of reality for any further corner r.
  If it has no solution with the star orientations of the core and r on a side, no corner of the shape is there. Skipping a side that holds g
  is sound (then that side is not forced, because the main model contains the same conditions for g). The final "POSSIBLE" is a real model of
  "all rules on all forced sides": every side with H false that is forced was checked against the rules.
- **Mirror unit** X[(0,1,2,3,4)]: valid because reflecting the points and the vectors keeps all true conditions and all rules and flips chi(pqc1c2c3);
  the argument is about real configurations, so it does not need the clause file to be symmetric.
- **Parity never for a star corner** (P692's warning): the only parity clauses are xor(...) with g in range(n, N) (cegar9) and parity_rule with
  g = NEWC (second.py); the CEGAR check uses the same g. Rules (ii), (iii) are about the 5-set b + T and need no further corner; their counts
  per level come from Theorem C and Theorem D (ii), not from parity.

Harmless details (not errors): (a) lam_clauses with condition side[b] contain the literal of the same 5-set twice: half of these clauses are
tautologies (they would forbid only a case the condition already excludes), the other half carry a doubled literal (drat-trim removes it);
45,696 tautologies per degree-9 file. (b) O marks impose nothing, so each word's model is weaker than "this word exactly"; fine for
"impossible". (c) cegar9 learns at most 12 facts per round; only speed.

### 2.2 My program and how it differs
mystar.py: c_i = 0..k-1, p = k, q = k+1, g (or r) = k+2. Clauses are made by testing all 2^m sign choices against the meaning
(3-term: 64 choices of 6 signs; 3|3: forbid all 44 non-3|3 choices; rules through face variables lambda(S,i) defined by XNOR, parity by
listing the 32 choices). No mirror fixing. CEGAR: main = CaDiCaL, forced test = Minisat22, all broken forced sides learned each round,
cores shortened by deletion; an assertion that g never lies on a side the r-model calls empty; at POSSIBLE, a separate evaluation of all rules
on all sides with H true. Results (out/my_WORD.log):
| word | result | rounds | facts |
|---|---|---|---|
| OOOPQPQPQ | IMPOSSIBLE | 36 | 1859 |
| OOPQPQPQP | IMPOSSIBLE | 3 | 221 |
| OPQPQPQPQ | IMPOSSIBLE | 2 | 229 |
| OOPQOPQPQ | IMPOSSIBLE | 55 | 1918 |
| OOPQOQPQP | IMPOSSIBLE | 54 | 1521 |
| OOPQPOPQP | IMPOSSIBLE | 40 | 1934 |
| OOPQPOQPQ | IMPOSSIBLE | 44 | 1587 |
| OPQOPQPQP | IMPOSSIBLE | 9 | 424 |
| OPQPOPQPQ | IMPOSSIBLE | 16 | 1281 |
| OOOOO, OOOOOPQ, OOOOOOOO (controls) | POSSIBLE | 1, 45, 1 | 0, 135, 0 |
Certificates of my own chain: all 9 final clause files VERIFIED by drat-trim; all my facts re-checked with Glucose3 on my point model and with
Glucose4 on B203's point model (geo() of cegar9), 0 unconfirmed; and one DRAT certificate per word for "every fact is valid" (file = point
model + one selector per fact + "some fact fails"): 9/9 no solution, VERIFIED.
Equivalence of the two base models (check_sem.py, words OPQPQPQPQ and OOPQOQPQP): (A) every base clause of cegar9 except the mirror unit
follows from my clauses (their helper "one" read as H and b on the side and no other star corner there): 0 not implied of 950,352 /
950,088; (C) every clause of mine follows from cegar9's base: 0 not implied of 791,472 / 791,322. So the models are the same.

### 2.3 B203's certificates
- check_cert.py: for all nine words the gz clause file is, in order, exactly the clause list that cegar9s.py builds for the word, followed by
  one clause [not core..., H(T,side)] per line of cert_WORD.facts; header 4551 variables. So the files are what the program says, and they come
  from the present (repaired) program.
- DRAT: cadical --binary=false file proof; drat-trim file proof: 9/9 VERIFIED (drat/all9.log; core counts equal to drat.txt).
- Facts: every one of the 1,531 facts (24 to 305 per word) has no solution in my point model with r on its side (check_sem.py part B), and one
  DRAT certificate per word for all its facts: 9/9 VERIFIED. So B203's chain (facts valid + final file impossible) is complete and certified.
- My rerun of second.py: the nine words 0 facts not confirmed and NO SOLUTION (also OPQPQPQPQ); controls SOLUTION EXISTS.

### 2.4 Real shapes (all with all edges present: the 12 records V = 12..23 and the 431 shapes with 10 corners)
- B203's validate.py 1: ALL RIGHT, 16 stars, 48 corners, 7,176,270 geometric clauses, 3,309 vector rules (3,020 broken): as in IDEAS.
- wordtest.py: 144 edges with typical surroundings, all words allowed: as in IDEAS.
- cyctest.py (cyclic shapes, alternating map, D = (V-3)/2): product rule 0 wrong at levels 1..4; wrong parity at level 1: 7, 11, 15, 19, 23;
  levels 2, 3, 4: 18..66, 30..126, 40..200 for V = 11..27, all linear in V and below 2^(L+5)·D. As in IDEAS. (Rule (ii) needs a shape near
  1/6 and cannot be tested on real shapes.)
- Mine, val_real.py 1 3 2: 48 real stars of degree 5..12 (most marks first), 62 cases (star + further corner + random whole-number vectors):
  57,709,278 point clauses true; 20,398,560 vector 3-term clauses true; 20,764 fan clauses true; on all 9,776 sides that really hold no further
  corner my rule clauses agree with a direct computation by outward normals and solved coefficients (no sign normalisation, unlike validate.py);
  5,827 sides called forced by my r-model with the real star orientations, all really empty. Mutation test: with the parity switch turned on
  purpose (tmp/mystar_mut.py) the same test on E3_V12 finds 123 of 490 sides where clauses and direct computation differ (true program: 0).
- Mine, factreal.py: 19,343 real stars; wherever the real marks contain the marks of a word with learned facts (after turning, mirror, exchange
  of p and q; 14,452 matches), every fact whose core holds there was tested: 59,591 facts (mine and B203's), all true. Real stars that contain the
  marks of five of the nine words exist (for example E3_V12 has OPQPOQPQP = OPQPOPQPQ); there 1,854 facts had a true core, all true. So the
  nine words are not impossible as point pictures: only the vector rules kill them.

### 2.5 Claim 2: all 44 words with my program
All 44 words of need_all.txt are IMPOSSIBLE (python3 mystar.py WORD 1500 0 out/c2_WORD; for the 8 degree-9 words that are also claim-1
words the runs of 2.2 count). Every final clause file is DRAT-VERIFIED and every non-empty facts file has a DRAT certificate (out/chain4.log).
| degree | words | rounds (facts) |
|---|---|---|
| 5 | OOOPQ, OOPQP, OPQPQ | 9 (22), 4 (29), 2 (19) |
| 7 | OOOPQPQ, OOPQOPQ, OOPQOQP, OOPQPQP, OPQOPQP, OPQPQPQ | 25 (513), 31 (254), 28 (184), 5 (184), 7 (92), 2 (87) |
| 8 | OOPQOPQP, OOPQOQPQ, OOPQPQPQ, OPQOPQPQ, OPQOQPQP, OPQPOPQP, OPQPOQPQ, OPQPQPQP, PQPQPQPQ | 0, 8 (184), 4 (203), 0, 4 (127), 0, 0, 0, 0 |
| 9 | OOPQOPQPQ, OOPQOQPQP, OOPQPOPQP, OOPQPOQPQ, OOPQPQPQP, OPQOPQPQP, OPQPOPQPQ, OPQPQPQPQ (runs of 2.2), OPQOPQOPQ, OPQOPQOQP | 55 (1918), 54 (1521), 40 (1934), 44 (1587), 3 (221), 9 (424), 16 (1281), 2 (229), 132 (2372), 97 (1530) |
| 10 | OPQOPQOPQP, OPQOPQPOQP, OPQOPQPQPQ, OPQOQPOPQP, OPQOQPQPQP, OPQPOPQPQP, OPQPOQPQPQ, OPQPQOPQPQ, OPQPQOQPQP, OPQPQPQPQP, PQPQPQPQPQ | 4 (152), 6 (364), 2 (163), 14 (738), 3 (205), 0, 0, 0, 5 (364), 0, 0 |
| 11 | OPQOPQPQPQP, OPQPOPQPQPQ, OPQPQOPQPQP, OPQPQPQPQPQ | 12 (1283), 13 (1626), 17 (1948), 2 (459) |
| 12 | PQPQPQPQPQPQ | 0 (impossible before any learning) |
"0" = no solution already before any learning (fans and the base conditions suffice). The word list itself is right (2.6).

### 2.6 "Degrees 4 and 6 are impossible altogether"
Claim 2 needs every word with psi >= 0 to be impossible for k <= 12. My enumeration (words_check.py) agrees with need_all.txt for k = 5, 7..12
(44 words, and the largest negative psi is -1/24 for every k <= 12, none with psi >= 0 for k = 13) but finds 4 + 6 more words with psi >= 0 of
degree 4 and 6 (OOOO, OOPQ, OPQP, PQPQ; OOOPQP, OOPQPQ, OPQOPQ, OPQOQP, OPQPQP, PQPQPQ). IDEAS covers them by "degrees 4 and 6 are impossible
altogether" with no file. It is true: OOOO and OOOOOO have no solution already before any learning, in my program (final files DRAT-VERIFIED)
and in cegar9.py (my rerun: IMPOSSIBLE, rounds 0). Since O imposes nothing, every word of degree 4 or 6 is impossible.
The reason is rule (ii) on the fans (with rule (ii) left out both are possible; without parity, product rule or the empty-side rule they stay
impossible). For k = 4 by hand: the fan of q in the hole of p has two triangles, both ears; each ear has two faces that are surface tetrahedra
at pq, so two positive lambdas, so pattern (5); the two ears share the face p q c_0 c_2 with opposite orientations, so one of its two lambdas is
negative. Contradiction. **To paste:** "Degrees 4 and 6 are impossible altogether: the words OOOO and OOOOOO have no solution already before any
learning (rule (ii) on the two fans does it), and O imposes nothing."

### 2.7 Repairs to section 5 of IDEAS (documentation only; every result holds on rerun)
- "first program, one word ... the nine words ... impossible (cegrun.txt, cegrun2.txt)": OPQPQPQPQ is in neither file (cegrun has 7 of the
  nine, cegrun2 has OOPQPQPQP). Its first-program run is cert1 (cegar9s), whose log cert1.txt lost all result lines; its clause file exists and is VERIFIED.
- "second program ... nine words ... (second.txt)": second.txt has 8 of the nine; OPQPQPQPQ is in cert2.txt.
- "controls: second.py on OOOOO, OOOOOPQ, OOOOOOOO: solutions exist": no file; true on my rerun.
- "for degree 12 (no learned facts needed)" with the second program: no file. (cegar9.py: high.txt.)
- The DRAT proof files are not kept; they can be made again from the clause files in about a minute each.
**To paste in place of the result column of rows 1 and 3:** "degree 9: all nine words IMPOSSIBLE (cegrun.txt, cegrun2.txt; OPQPQPQPQ only by
cegar9s.py, clause file cert_OPQPQPQPQ.cnf.gz); second program: NO SOLUTION and 0 facts unconfirmed for all nine (second.txt, OPQPQPQPQ in
cert2.txt); controls: rerun by B215, solutions exist."

### 2.8 Which rules the proof uses (experiment copy exp_rules.py of my program, with switches; all runs re-learn their own facts)
| word | without parity at levels >= 2 | without product rule at levels >= 2 | without any parity | without rule (ii) | only (i), (ii) | (iii), (iv) only at levels <= 1 |
|---|---|---|---|---|---|---|
| OPQPQPQPQ | impossible | impossible | impossible | POSSIBLE | POSSIBLE | impossible |
| OOPQPOPQP | impossible | impossible | impossible | POSSIBLE | POSSIBLE | impossible |
| OOOPQPQPQ | impossible | impossible | impossible | POSSIBLE | POSSIBLE | impossible |
| the other six of the nine | | | | | POSSIBLE | impossible |
| OOOPQ (claim 2) | POSSIBLE | POSSIBLE | POSSIBLE | | | |
| OOOO, OOOOOO | impossible | impossible | impossible | POSSIBLE | | |
The last column is certified: for all nine words the final clause file and the facts file are DRAT-VERIFIED (out/chain5.log; the variant has
exactly 408 x 112 = 45,696 more clauses than the full model for k = 9, as it must: parity split into "no star corner beyond" and "one beyond").
"Levels <= 1" means: rule (i); rule (ii); the product rule only where (ii) already gives it; parity with g only for tetrahedra of the surface and
hole tetrahedra. That is exactly the content of P692 Theorem C (PROVED there, reader B188), parity with a further corner g, never with a corner
of the star. **So claim 1 does not need Theorem D, nor rules (iii) and (iv) at levels >= 2.** IDEAS section 6 item 2 ("it is really used") is
right for claim 2 (OOOPQ is possible without parity at levels >= 2) but not for claim 1: there it came from keeping B203's old facts
(second_p.py); with facts learned anew levels <= 1 suffice.
**What is then left to prove for claim 1 (for B214):** Theorem C of P692; that for all but o(V²) edges f some further corner g makes rules (i),
(ii) and the level-0/1 parity hold at ALL facts of the star of f at once (each fact lies in O(1) stars; average over g); and the count of IDEAS
section 3 (block rule, h >= 5 on average). The programs settle the rest.
**To paste in IDEAS section 6, item 2:** "For claim 1 rule (iv) for L >= 2 is not needed: with (iii) and (iv) only at levels 0 and 1 (P692
Theorem C) the nine words stay impossible when the facts are learned anew (B215, DRAT-checked). With rules (i), (ii) alone they are all possible.
Claim 2 uses levels >= 2 (for example OOOPQ)." 

## 3. What I checked by computer, and what not
All in /home/claude/solve/rv/B215/. Solvers: PySAT (CaDiCaL 1.5.3, Minisat 2.2, Glucose 3/4), CaDiCaL binary, drat-trim.
| what | command | result |
|---|---|---|
| DRAT on B203's nine files | drat/run_all.sh | 9/9 UNSAT, VERIFIED (drat/all9.log) |
| B203 file = builder + facts | python3 -B check_cert.py WORD (run_cc.sh) | 9/9 exact (out/check_cert.log) |
| meaning, two directions | python3 -B check_sem.py WORD ABC | OPQPQPQPQ, OOPQOQPQP: 0 not implied either way; part B (facts) for all nine: 0 unconfirmed |
| my program, nine words + controls | python3 mystar.py WORD 1200 0 out/my_WORD (run9.sh) | nine IMPOSSIBLE, three controls POSSIBLE |
| DRAT on my nine final files | drat/run_mine.sh | 9/9 VERIFIED (drat/mine9.log) |
| my facts, two other solvers | python3 -B verify_facts.py ... | 0 unconfirmed (out/verify_facts.log) |
| DRAT certificate of all facts | facts_cnf.py + cadical + drat-trim (chain3.sh) | B203's and mine, 9 + 9 VERIFIED (out/chain3.log) |
| degrees 4, 6 | mystar.py OOOO / OOOOOO; cegar9.py same | IMPOSSIBLE (round 0), DRAT VERIFIED |
| rules needed | exp_rules.py WORD seconds DROP | see 2.6, 2.8 |
| word lists, h, psi | python3 words_check.py | as in 2.6 (out/words_check.log) |
| real shapes | val_real.py 1 3 2; factreal.py; B203's validate.py 1, wordtest.py, cyctest.py, second.py (chain2.sh) | all right (val/) |
| claim 2, all 44 words | chain3.sh (b), chain4.sh (b) | 44/44 IMPOSSIBLE; 36 + 8 final files VERIFIED; facts files VERIFIED |
| which rules are needed | chain4.sh (a), chain5b.sh | table of 2.8; levels <= 1 certified for the nine |
| mutation test of my real-shape check | tmp/mystar_mut.py (parity switched on purpose), tmp/val_small.py | mutant: 123 of 490 sides differ; true program: 0 |
**Not checked:** the mathematics of sections 2 and 3 (B214): above all that for almost every edge f one g makes all rules hold at all facts of
the star together, rules (iii), (iv) at levels >= 2 (needed for claim 2 only), the block rule, the counts of claims 1 and 2 (I checked only the
word lists and the psi and h values);
Theorems C and D of P692 (used as stated); B203's C++ programs (star9*, starfree, chain, gen, own*) and the claims of IDEAS section 7; psi.py,
lpneed.py.
My own programs (mystar.py and the checks) are UNREVIEWED.
