**VERDICT: CORRECT. Theorem 43 holds (no full 4 x 3 track in signs (+)); my own program, written from the text before I opened h12-prover, also finds NO SOLUTION.** No gap and no error in steps 1 to 5. Three small repairs of wording (R1 to R3). Part (c) also rests on quoted results.
B352, cold reader, 2026-12-25.

| Item | Verdict | How checked |
|---|---|---|
| Step 1, rays and heights | CORRECT | by hand |
| Step 2, small move, zero list | CORRECT | by hand + all 2380 determinants |
| Step 3, rules (S), (+) | CORRECT | by hand + real sign patterns |
| Step 4, member rule | CORRECT (R1: say what zero weights do) | by hand, identity on random integers, real members |
| Step 5, computer | CORRECT, reproduced | own program; the author's file also checked |
| Theorem 43 without (p0,q0,x0), or without (p3,q5,x2) | CORRECT | own program, two runs |
| Remark on P822 (0 pair rules, 368 triple rules broken) | NOT CHECKED (not used in the proof) | - |
| (a), (b), (d) | CORRECT | by hand; exact test of m43_1 |
| (c) | CORRECT, given its quoted parts (R2: wording) | by hand, B351 read |

## 1. Steps 1 to 4 by hand
**Step 1.** y.r + h_r is p_i(v) - f(v), q_j(v) - g(v), and for a hub h_y - f(v) - t_y g(v) = -F_y(v). So the hub sign is right: F_y(v) < 0 gives > 0. It is 0 exactly on the member's own three rays. The height belongs to the ray, not to the member.
**Step 2.** The coefficient of v1 in p + t q is p' + t q' > 0, so after a small move of p', p'', q', q'', t (constants fixed) v1 can be solved again near v; the other conditions are strict and finitely many. A determinant that is not the zero polynomial is nonzero after an arbitrarily small move. Zero list: p's, E1, E2, E3 have 4th coordinate 0; q's, E1, E2, E4 have 3rd coordinate 0; hubs, E3, E4 lie in a plane. Exact samples show that every other determinant is not identically 0. Counts: 286 zero, 37 known, 2057 unknown (author: 2057).
**Step 3.** (S) is the three-term Grassmann-Pluecker relation. With one zero term the other two must have opposite signs; one nonzero term alone never occurs (tested for all choices). (+): 36 determinants with three axes and 1 with four are nonzero, all with fixed sign.
**Step 4.** With w(a,b) = (-1)^(a+b) det(E-a-b) for places a < b, w(b,a) = -w(a,b), the dependency D^a is w(a, .) up to a fixed sign, and w(b,c)w(a,.) + w(c,a)w(b,.) + w(a,b)w(c,.) = 0. This gives the signs c_i. The rule's proof is right. Terms with r in m_i vanish whatever the sign of D_i(r), so a member may have three, two, one or no rays in E; its missing rays are simply not used. All other terms have y.r + h_r > 0, so one strict D_i(r) is enough.
**R1.** The text asks for three weights of one sign. If a weight is identically 0, the rule still holds for the remaining D's (it becomes a pair rule), provided a D with nonzero weight has the strict term. My program uses it in this form. The author's form is a special case, so nothing breaks.

## 2. Step 5 with my own program
code/tr.py builds all (S) clauses, solves, looks for broken member rules on all 1716 six-ray sets (every pair and triple, all members), adds them and repeats.
- (S) clauses: **2,114,936**, the author's number (2,114,748 different ones). (S) and (+) alone: has a solution.
- **4 x 3, signs (+), 12 members: NO SOLUTION** after 26 rounds and 6,430 member clauses (18 s). The final formula is contradictory in cadical 1.5.3, glucose4 and minisat22. Each of the 6,430 clauses was certified again one by one, from its own signs only.
- One member not asked for, all 12 cases: NO SOLUTION exactly for (p0,q0,x0) and (p3,q5,x2). The other ten sign problems have a solution (this alone does not give a real track).
- *After* my answer I read the author's formula (track43.cnf.gz): its (S) part equals mine clause for clause; its other 77,368 clauses are **all** certified by my rule; it is contradictory in my run too.

No proof file was checked by an independent proof checker (none allowed). "Contradictory" rests on three solvers, two formulas and two programs.

## 3. Controls
- 3 x 3, signs (+): HAS A SOLUTION (17 rounds). 4 x 3 without the sign constants (only -1 entries and t > 0 kept, 17 known): HAS A SOLUTION.
- cert_diag_4_3 (hubs divided by s): exactly 12 of 12 members, not in signs (+); breaks no rule.
- Real 3 x 3 tracks: TRACK33 (after a move of relative size 1e-8, all members kept) and the six s33 files: 9 of 9 members, no rule broken. **R3:** in the s33 files the hubs are stored in another order: the digits in the name (021, 102) say which stored hub is x0, x1, x2. Read as stored, the 021 and 102 files have only 5 to 7 members. The claim says 9 real tracks; I had these 7.
- Real 4 x 3 files m43 (nine files, 10 or 11 members): no rule is broken by their true members, also when all 21 to 30 true triples outside the track pattern are used. If the missing member is claimed as well, 16 to 65 rules break. So the rules do see the missing member.
- 90 random exact configurations with 659 members: 0 rules broken. All (S) clauses hold on two real sign patterns.

## 4. Corollaries
**(a) CORRECT.** Keep p0..p3, x0..x2, q0..q5; deleting keeps members and signs (+).
**(b) CORRECT.** m43_1 has exactly 11 members in signs (+), missing (p0,q2,x2) (exact fractions). With the theorem the maximum is 11.
**(c) CORRECT, given what it quotes.**
- *Follows directly:* g(m,m) <= m^2 - floor(m/4) floor(m/3). Disjoint 4 x 3 windows of consecutive indices each miss a member.
- *Follows with Furstenberg-Katznelson (quoted):* g(m,m) = o(m^2) in signs (+), with no useful rate. The theorem covers every order of the t's, which B351's warning requires.
- *Follows with Theorem R as well (B348 calls it correct after repair; I did not check it again):* o(m^2) for **tracks** in all of (PP). First fix K, let m grow, then let K grow.
- **R2.** "o(m^2) also in all of (PP)" must read "for m x m tracks in all of (PP)". It is not a bound for all families in (PP). A full 4 x 3 track does exist outside signs (+); full m x m tracks are impossible there only for large m.

**(d) CORRECT.** Not given: (LIN), (PP), (LOW*), any rate m^(2-d), families without the index pattern k + x. Also not given: anything about 3 x 4 (B351 section 4: no known symmetry), and nothing outside signs (+) for a fixed small size.

Files: /home/claude/blitzC/B352/code (tr.py rules and solver; real.py, perm33.py, more.py real data; second.py, theirs.py second checks; om.py omitted members; logs run43.log, any.log). No program is running.
