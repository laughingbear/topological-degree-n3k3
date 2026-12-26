# B445: cold reading of PROOFS-ramsey.md, 2026-12-25, 21:30 PT. No mistake found.
Whole claim: **CORRECT AFTER REPAIR** (repairs of wording and of one source only; computer-assisted). No human has checked it.

## Step 1, Ramsey: CORRECT AFTER REPAIR
Derived again: words -> rows, columns, hubs; 1 <= j,k <= m = (3^N+1)/2, M = 2m-1 = 3^N; d1, d2 > 0; 4, 4 and 9 different indices by uniqueness of sum e_p 3^(p-1); nine words V. Program (enc.py): 300 random 2-parameter words of length 2 to 7 with real whole numbers all give exactly the nine windows of section 3.
Source, read through a machine summary, not the 1971 paper: arXiv 1303.5001 Thm 2.2 (all words of one length n >= N, m-variable words coloured, d-variable word found) is the statement needed, with m=1, d=2. Hubicka arXiv 2009.00967 Thm 2.2 (length at most N) is also enough as it stands: W(V) with V of length 2 has length |W| <= N.
**Repair that removes this source: Hales-Jewett is enough**, because the eight windows (L,s), (s,L) are already contradictory. S = {0,1}^2, L the parameter, r = 2^35, T = r+1 blocks of lengths N_1,...,N_T.
 Treat the blocks in the order i = T,...,1. When block i is treated, W_l is known for l > i. Colour u in S^(N_i) by the function
 (p, t_(i+1),...,t_T) -> colour of the word p u W_(i+1)(t_(i+1)) ... W_T(t_T),
 p any word over S+{L} of length N_1+...+N_(i-1), t_l in S+{L}, at least one L in p or among the t_l. The number of such functions depends only on r, T and N_1..N_(i-1), so the N_i can be fixed beforehand in the order 1..T. Hales-Jewett gives a 1-parameter word W_i for which this function is the same for all four W_i(s).
 At the end the colour of W_1(s_1)...W_i(L)...W_T(s_T) does not depend on the letters s_l, l != i; call it c_i. Two of c_1..c_T are equal, c_i = c_j, i < j. Put (0,0) into all other blocks, L1 into block i, L2 into block j: a 2-parameter word whose eight windows have one colour. QED

## Step 2, general position: CORRECT AFTER REPAIR (wording)
(a) all index choices checked. (b) y_t is fixed by its values on the three independent corners and w_t, moves continuously, equalities stay, finitely many strict inequalities stay. (c) correct. Circle lemma derived again (Motzkin); used in the right direction (no circle => heights).
Repair: Theorem, old "the M^2 members a_(j-k) b_j c_k are not a circle-free family"; new "... are not a circle-free family of real triangles (three independent rays each)".

## Step 3, clauses: CORRECT
Three-term relations, F1, F2, (i)-(iii) derived again. Common heights of three triangles know nothing of a, b, c, so a rule may be carried to any three members of the same sharing pattern under every renaming that keeps the pattern; a mirror image reverses all signs.

## Step 4, computer: CORRECT, own programs written from the text
| test | result |
|---|---|
| classes 9 / 8 windows | 2100 / 2135 |
| G / F clauses 9 windows | 2,937,664 / 684 |
| 9 windows, no circle rules | SAT |
| 9 windows, own rules (25 learned by rank 5) | UNSAT |
| 8 windows, own rules (23) | UNSAT |
| only the 14 printed rules, 9 / 8 windows (103,648 / 115,264 clauses) | UNSAT / UNSAT |
| no gluing, with circle rules | SAT |
| 9 windows, shape P only (all P rules) | SAT |
| four windows of step d1; seven of the eight windows (without ((1,1),L)... see note) | SAT; SAT |
| the 14 rules in rank 5, both signs | UNSAT, each minimal |
Note: '7' = windows (L,s) for all s and ((0,0),L), ((0,1),L), ((1,0),L).
Proof files: glucose4 proofs, checked by my own RUP checker (rup.cpp): 14 rules, main8 (3,065,266 clauses), main9 (3,041,996), and the author's core_w8.cnf (3,397): all VERIFIED. Not checked: that core_w8.cnf is part of the author's encoding (not needed, main8 replaces it).
Real grids (EXACT): 5x9 (10 placements), three complete 6x8 (8 placements each): 0 clauses of G, F broken, 0 of 560 triples fire. Pak's free grid moved a little: F 0 broken, 25 triples fire, only 2 or 3 of 35 places unequal. 2,000 random triples: signs forbid 796, none has heights (FLOAT, LP).

## Step 5, consequence: CORRECT AFTER REPAIR
Theorem G read again: right, rests on Furstenberg-Katznelson (quoted). So circle-free parts of an m x m grid have o(m^2) members.
Repair, common heights: old "three members of a family with common heights have common heights"; new "... of a family with common heights in which no two members share an edge ..." (faces of a convex shape may share edges; then 2(a) does not apply).
Does not follow: (RPS) or the wall for general families; any named M; a rate; anything for free families without the circle condition.
