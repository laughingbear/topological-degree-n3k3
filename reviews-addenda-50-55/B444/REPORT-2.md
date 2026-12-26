# B444, cold reader, Part 2: PROOFS-ramsey.md (2026-12-25, 21:25 PT)
**Whole: CORRECT (computer-assisted). I looked for a mistake and found none.** For M = 3^N no complete M x M grid is circle-free. Two improvements below: the Ramsey step can rest on Hales-Jewett alone; there is now a checked proof file. Own programs only; the author's programs, core files and folder were not opened. The author and I are both Claude: this is not a human check.

## 1. Ramsey step: CORRECT
Statement. Main theorem of Graham and Rothschild (1971; read through a machine summary of the paper, section 7): finite A, constants B in A, permutation group H, k >= 0, numbers t_1..t_r; for n >= N each colouring of the k-parameter subsets of an n-parameter set has a t_i-parameter subset with all its k-parameter subsets of colour i. Take A = B = {0,1}^2, H trivial, k = 1, all t_i = 2. For k = 1 a line and its 1-parameter word determine each other. This is exactly what the text uses. The arXiv 2009.00967 version (length at most N) agrees, but was not needed.
Cells: digits 0/1 to base 3 give rows and columns in 1..m. d1, d2 > 0 have disjoint non-empty digit sets, so e1 d1 + e2 d2 (e in {-1,0,1}) are nine different numbers. Lines of a 2-dimensional subspace: (4+1)^2 - 4^2 = 9. The nine lists of 7 points in section 3 agree with mine, made from whole-number cells.
**The theorem is not even needed at full strength (PROVED here).** The eight windows (L,s), (s,L) suffice for the computer part, and they follow from Hales-Jewett:
Let r = 2^35, R = r+1 blocks of lengths N_1,...,N_R, chosen in this order. chi colours the 1-parameter words. For block j a *context* is a word u on blocks 1..j-1 together with symbols t_(j+1),...,t_R in S or L, such that L occurs in exactly one place of the description (inside u, any number of times, or as one t_i). Their number does not depend on N_j; let N_j be the Hales-Jewett number for 4 letters and r^(number of contexts) colours. Choose w_R, w_(R-1), ..., w_1: colour z in S^(N_j) by the function context -> chi(u z w_(j+1)(t_(j+1)) ... w_R(t_R)); Hales-Jewett gives a 1-parameter word w_j for which this function is the same for w_j(s), all four s. Hence chi(w_1(s_1)..w_i(L)..w_R(s_R)) does not change when any s_j, j != i, is changed: it is a number c_i. With R > r two are equal, c_i = c_i', i < i'. Put L1 in block i, L2 in block i', constants elsewhere: all eight lines (L,s), (s,L) have one colour. QED

## 2. General position: CORRECT
(a) checked case by case, with the index ranges. (b) "every three have common heights" is finitely many strict inequalities once y_t is fixed by its values at t and at w_t: open. The equalities hold by definition. (c) right.
Circle lemma: used in the direction "no circle and no crossing => common heights" (Motzkin half of P922 Lemma 1). I went through that half again: correct. The case v = 0 is a crossing, excluded by free.

## 3. Windows and gluing: CORRECT
2100 classes (nine windows), 2135 (eight), none glued to its negative.

## 4. Clause families: CORRECT
(G), (F1), (F2): derived again. (C): each rule is about any three triangles of its shape, so every naming of the corners by roles is allowed; a mirror image reverses all signs and keeps common heights, so the reversed row is allowed too. Glued signs are then only substituted. That is a legitimate transfer.
Own rank-5 program (56 / 126 variables), rows read from the table: all 14 rows (CaDiCaL and Glucose) and all 14 reversed rows (Glucose) unsatisfiable; without a row satisfiable. For the 14 rows as printed also by proof check, most by unit propagation alone.
Control: 240 real random triples with common heights (120 for each shape), lifted, exact determinants: 0 violated rank-5 clauses, 0 rule matches.

## 5. Computer part: CORRECT
Own encoding, written from the text; it uses the 14 rules of the table, each checked as above. All clause counts agree with the text.
| problem | classes | clauses G / F / C | result |
|---|---|---|---|
| nine windows | 2100 | 2,937,664 / 684 / 103,648 | UNSAT (CaDiCaL, Glucose) |
| eight windows | 2135 | 2,949,296 / 706 / 115,264 | UNSAT (CaDiCaL, Glucose) |
| nine / eight, no circle rules | | | SAT |
| no gluing, all rules | 2380 | 2,970,240 / 860 / 142,656 | SAT |
| only step d1; only step d2 | 2275 | | SAT |
**Proof files:** Glucose proofs (nine: 1,717 lines; eight: 3,570) VERIFIED by my own checker rup.cpp (reverse unit propagation, about 40 lines, own code). The eight-window proof is rejected, as it should be, when the circle rules are removed. No standard checker (drat-trim) was on the machine.
**Real grids (EXACT):** all sub-grids with step pairs (1,3), (3,1) in complete circle-free 5x9 (10), 6x8 (16), 6x7 (12), 5x8 (8): 46 sub-grids, no zero determinant, 0 violated clauses of F and C (G tested on the first two of each file). So the rules and their transfer are not too strong on real objects. None is near to equal windows (at least 75 signs would have to change).

## 6. Consequence: CORRECT
Theorem G (its proof read again; the theorem of Furstenberg and Katznelson is quoted, not checked): every circle-free part of an m x m grid has o(m^2) members. Common heights for all imply them for every three, so the same bound holds there.
Does NOT follow: anything for families that are not parts of a grid; 7 x 7 or any named size; a useful M; a rate; anything for free families alone.

## Suggested changes (none is needed for correctness)
1. Section 1, old: "A reader should check the wording at the source." New: "The 1971 main theorem with A = B = {0,1}^2, trivial group, k = 1, t_i = 2 is this statement. The eight windows with steps d1, d2 need only Hales-Jewett (B444, REPORT-2)."
2. Section 5, old: "There is no DRAT file". New: "Proof files nine.drup, eight.drup (B444), checked by rup.cpp".
3. Status line, old: "two separately written encodings by the same author". New: add "and a third by the reader B444".

## Not checked
The original pages of the 1971 paper by eye; the author's programs and core files; sections 6.2 to 6.5 (except as listed) and 8; a standard proof checker.
## Files
r2.py (rules, rank 5), ctl5.py, ctl5det.py, glob.py (17-point problem), real.py, proof.py, proof.log, rup.cpp, eight.drup, nine.drup. proof.py writes the .cnf files again to /tmp (it needs raw.pkl from glob.py).
Note: besides the two grid files named in TASK2, I also read ../breaker-calib/found-6x7-1.json and found-5x8-3.json for the real-grid control.
