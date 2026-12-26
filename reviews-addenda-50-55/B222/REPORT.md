# REPORT B222: second cold reader of the chain of P706 (main weight: computer part), 2026-12-25
All by Claude; no human has checked it. "Own" = written by B222 without use of code of others. One process in the cloud.
**In one sentence: I did not break the chain. One rule was used outside P2' (parity, 3 patterns; harmless, and gone in final2); the "relabelling" step was not proved anywhere and is proved here (section 2).**

## 1. Verdicts
| item | verdict | reason |
|---|---|---|
| P706 step 1 (Theorem C), 2 (levels) | CORRECT | table of def, constants 36, 4.8 redone by hand; levels: read B214 and recomputed the share in another way (sum over sizes) |
| step 3, 4 (kinds, six relations) | CORRECT | relations derived again by elimination (leading terms; the exact rest terms R5, R6 only read) |
| step 5 (ball W) | CORRECT | proof read; own list of balls built corner by corner gives, with kinds, the count of B220 feature by feature for k = 5, 7, 8, 9 |
| step 6 (Lemma L') | CORRECT | the pattern must keep P1', P2', P3: section 3 |
| step 7a, sat.py (B220) | CORRECT WITH REPAIR | rule (iv) was applied to p q c c' (nobody beyond) without an own fan triangle: breaks P2' in patterns 61, 106, 107 only. With the strict rule all three stay IMPOSSIBLE (sat.py made strict, and own encoder). final2 does not contain them |
| step 7a, piece2 + objs.py (A2) | CORRECT | no input line breaks P1' or P2'; the parity rule hangs on the same switch `ha` as the others |
| table of one tetrahedron | CORRECT | 2200 kinds with all sign choices recomputed with the own encoder: equal in all. Its use for sides without own fan triangle needs the lemma of section 2 |
| step 7b, star.cpp and A2 v5: matching | CORRECT | section 4: 8397 stars, 0 differences; the fault of the 109 version (turned gluing) is gone in both |
| step 7b, F >= 3/25 for every degree (H1) | CORRECT | fixed point run again, 41,684 inequalities checked again; k <= 11 confirmed by complete own lists; k = 5, 7, 8, 9 also without any pattern list, node table or parity |
| step 7c, open ends (H2') | CORRECT | C0 = 0, D = 20; run again; also with free signs (section 2) |
| step 8 (final count) | CORRECT | with H1 for all degrees K is not needed. eta0 of order 10^-15 (below) |
| final2 (134 patterns, no parity, F >= 1/10) | CORRECT | section 5 |
| P706 as a text | needs filling | placeholders @@STATUS@@, @@ETA@@, @@COMP@@, @@DETAIL@@; step 8 should cite 3/25 (or 1/10), and the lemma of section 2 must be added |

## 2. Lemma (sides with a negative tetrahedron p q c c')
**Setting.** A real star, W its tree. For a ring side s = cc' the tetrahedra of W at s form a chain; one end tetrahedron holds the triangle of F_q on s, the other the triangle of F_p on s (they may be the same tetrahedron); every glued triangle of the chain holds s. Call s *bad* if the surface tetrahedron p q c c' is negative.
Z1 = tetrahedra of W with an unclean fan triangle. For a tetrahedron outside Z1 write its label: true kinds, true surface bits, true signs of p+t, q+t on glued triangles, true sides, **but a bad ring side is written "side of the p-fan, negative towards its p-face" (label 2 of star.cpp; label P with the reversed sign in A2)**.
Z2 = tetrahedra outside Z1 whose label is excluded by the table of one tetrahedron. Z3 = the tetrahedra of a largest family of disjoint occurrences of listed patterns that avoid Z1 and Z2. Z = Z1 + Z2 + Z3.
> **Lemma.** (a) Both ends of the chain of a bad side are in Z1. (b) Each tetrahedron of Z2 has a bad fact that satisfies P1' and P2'; so Z2 is charged by Lemma L' like a pattern with s0 = 1. (c) Each connected part of W without Z, with these labels and o open ends, is one of the objects of the open run, with the same weight. Hence H2' holds for it.

*Proof.* (a) Let t = cc'x be a fan triangle on s, say at (p,q). In the five-set p+q+t the face opposite x is p q c c', a surface tetrahedron, so lambda_x is its sign: minus. So the pattern is not (5); if it is (1), this negative face lies on the border, so the pair is not clean.
(b) What does the table use for a tetrahedron T of W? The facts of T with P1' and P2', and the sign of p q x y at each side as written in the label. The written signs are true: at a good ring side the sign is plus, at a bad one minus, at an inner side it is read from the fan triangle for which the side is negative (exactly one of the two, because their third corners lie on different sides of the hyperplane p q c c'; this needs no clean triangle).
So if all facts of T that satisfy P1', P2' were good, the real signs would be a solution. Hence one is bad. A side with own (clean) fan triangle is positive by (a). The exclusions that use a side without own fan triangle therefore use a true statement about a label, not a fact that must be charged.
(c) Let T be a tetrahedron of the part and s a bad side of T. By (a) T is no end of the chain, so both faces of T at s are glued in W (to a tetrahedron of the part, or open).
 1. *Kinds and weights.* No border triangle of T contains s. So kinds, bits and weights of all fan triangles of the part are unchanged.
 2. *The type is allowed as a production.* A side of the p-fan needs a glued q-face at it: true. The sign choice is allowed because T is not in Z2.
 3. *Glued triangles.* In a glued triangle t of T at s the diagonal of the neighbour is a side x of t; x is a real inner side, so x is not s and is not relabelled. So the entry data (which side is the diagonal, its sign, the label of the third side) are real, and only the third side can be s. The neighbour, if it is in the part, is in the same chain and writes the same label for s; so both sides of the gluing agree.
 4. *Several bad sides.* Relabelling at one side touches only the label of that side; 1 to 3 hold for each side by itself. A glued triangle has a real inner side x, so not both of its other sides than the own diagonal can be ring sides.
 5. *Ends.* The run has an open end for every one of the 80 entry states (label of the third side, two signs of sides, two signs p+t, q+t), with empty memory, cost D. In the real star the chain of s runs into Z1 at both ends, so no part would have to close there with a side of the p-fan that has no diagonal.
 6. *No pattern appears.* A pattern asks for border triangles, kinds, bits, glued triangles with a given diagonal, and ring sides. The first four are unchanged, a ring side is lost. So a pattern present after relabelling was present before; but Z3 is a largest family, so none is left. (A2's rows: every set of allowed side labels contains R, and fixed signs stand only on sides of own fan triangles, which are never bad outside Z1.)
 7. *Small cases.* k = 4: the only tetrahedron is in Z1. A part of one tetrahedron with 1 to 4 open ends is a root form of the open run. If Z is empty there is no bad side, and H1 is used. QED
**Consequences.** Number of open ends <= 4|Z|, so B217 4.4 / B218 go through with |Z| <= s0 nu + c, nu counting listed patterns and excluded single tetrahedra together.
**Test.** lab6/star.cpp has a sixth side label "ring side with p q c c' negative, both faces glued or open", with the reversed sign, carried along the chain (414 more productions; ring sides asked for by patterns still count as present). Results: 137 table: closed 12/100, open (D = 20) 12/100; final2: closed 1/10, open 1/10; all FIXED, the same least totals as without the label. So the statement also holds directly with a free sign.

## 3. Strictness: P1', P2', P3 for each of the 137 patterns
- **Structure** (pats.py): own reading of final137.pat. In all 137: every named corner is a corner of the connected part, the part is a tree, every glued triangle is a q-face of one and a p-face of the other tetrahedron, every triangle object lies on the border at the right fan. At most 10 ring corners and 7 tetrahedra. No pattern lists a ring side without an own fan triangle.
- **sat.py, clause by clause** (audit.py, all clauses that hold signs, about 11.6 million): P1' and P3 always kept. P2' kept in all 134 patterns without parity, for known and for learned facts (the condition stands in the rule clause, so learning does not matter). **Broken in 61, 106, 107:** `rules()` makes rule (iv) for T = p q c c', nobody beyond, also when cc' has no own fan triangle. Repair: put the condition of rule (i) on rule (iv), too.
  Strict sat.py: 61, 106, 107 IMPOSSIBLE (with objects only and with the part).
- **A2**: all `adm`, `facet`, `deg3` lines of all 137 inputs (with and without W tetrahedra): 0 lines break P1'/P2'. In piece2 the positivity and the parity clauses hang on `ha`, which is true for T = p q c c' only with a listed side or with a third ring corner beyond.
- **Own encoder** (mysat.py, strict by construction): **all 137 IMPOSSIBLE** (run137.txt, run137b.txt; 61, 106, 107 with parity, the others without).
- **DRAT with the own encoder** (cert15.py): 0, 20, 22, 43, 61, 66, 67, 79, 90, 101, 105, 106, 107, 111, 119 (11 random + the three of 10 corners + all with parity): final lists and every used learned fact VERIFIED by drat-trim, 15 of 15.
- Real shapes (real.py, whole numbers, 30 stars of degree 5 to 8, further 72 of degree 4): 1.4 million geometry clauses true, second model true for every other corner, the rule clauses of 3626 pairs (T, side) broken exactly when a direct computation says so.
- An error of mine, for the record: my parity clause was first switched off by a wrong literal, so 61 and 106 looked possible. Found by comparing with sat.py, corrected, both repeated.

## 4. Matching: is a pattern used only where it occurs?
Code read: star.cpp keeps, for each glued triangle, which side is the diagonal of the neighbour (`ch`), so a turned or mirrored gluing is another entry; A2 v5 numbers half patterns with the position of a reference corner.
Tests with an own matcher (match.py; places a pattern tetrahedron by tetrahedron, all 8 positions):
| test | stars | starfix | A2 rows run through the binary fixp |
|---|---|---|---|
| adv.py: random stars around patterns, all patterns at once | 1370 (degree 5 to 17) | 0 differences, with and without node table | not run |
| adv2.py seeds 1, 2: star that holds the pattern, then one gluing turned or mirrored in every valid way, one surface bit less, kinds changed; against this ONE pattern | 8397; all 137 patterns met | 0 differences | 0 differences on 5248; the other 3149 hold a tetrahedron kind that A2's base table excludes |
Of the mutated stars 5706 no longer hold the pattern: none is reported. Regluings that by chance still hold it (296) are reported by both.
**Completeness for small degree** (own lists): the number of stars with F < 3/25 up to symmetry is 5, 28, 352, 1332, 21330, 56508 for k = 5, 7, 8, 9, 10, 11 (none for 6). Each holds a pattern, except 23 of degree 10, which have no allowed signs in the node table.
**Without any list** (full.py, all corners of the star named, own learned facts, no parity): k = 5, 7, 8, 9: 1, 5, 3, 2 contradictions found by the program itself cover all 5, 28, 352, 1332 stars. **No star with F < 3/25 survives.**

## 5. final2 (134 patterns, no parity, l = (0, 5/2, 19/10, 8/5, -10, 16/5))
- The list is the 137 list without 61, 106, 107, nothing else changed. So sections 3 and 4 hold for it pattern by pattern, now with no P2' fault. The node table is the same file. sat.py differs only in never using parity.
- Weights are exact multiples of E1..E6 (checked by hand).
- starfix, all 134 at once, on 4170 stars of section 4: 0 differences with my matcher and sign search, node table on and off.
- Open run repeated: FIXED, 1/10. **A2's own rows, fixp and check.cpp on this list (first confirmation by the second program):** closed FIXED, least total 1/10, 36,820,664 combinations OK; open (D = 20) FIXED, 41,943,456 combinations OK.
- Own lists k = 5 to 10: all 5, 22, 378, 1787, 20866 stars with F < 1/10 are excluded.
**Recommendation: use final2 as the table of the theorem.** Rule (iv), the corner g and P3 are then not needed at all, and the first constant of Lemma L' applies.

## 6. Constants
n0 <= 10, L0 <= 8, s0 = 7, L = 10, C0 = 0, D = 20. final2: eps = 1/10, A1 = 12288*12*47*2^8 = 1.8*10^9, A = 1.2*10^10, eta0 = eps/(9[A(eps+4D+31L)+600L]) = about 2*10^-15 (for V >= V0; smaller V by 12d <= 2V^2 - 7V).
If R71 is to be avoided: 3 E3 <= 2F gives E3 <= V(V-3)/3 and N >= V^2/6, enough for some constant when H1 holds for all degrees.

## 7. Not checked
R71 / R2 (read B191 only); the exact rest terms R5, R6; other shapes than those of real.py; DRAT for all 137 with the own encoder (15 done); full.py for k >= 10; shapes with missing edges are not covered by the theorem.

## 8. Files (/home/claude/gap1/B222)
trees.py, cmpnone.py (lists of balls); mysat.py, full.py, full8.txt, full9.txt; pats.py, audit.py, run137*.txt, cert15.*, real.py; match.py, adv.py, adv2.py, cmpP.py, cmpT.py, cmpP_*.txt; node.py, node_t.py, cover.py, cover_f2.py, f2_adv.*, a2f2.py; lab6/ (free sign), w220/ (copies of B220's files), NOTES.md.
