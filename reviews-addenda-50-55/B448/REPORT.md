# REPORT B448: Theorem A of P928
**No error found. Theorem A, its Addition, Lemma GP and Finite Lemma F2 hold, given P926, P922 and Long's Theorem 2.5. Repairs are of wording only.**

| item | verdict |
|---|---|
| 1a quote of Long, Theorem 2.5 | CORRECT: same hypotheses, same order (k, m, eps, then N, then G and A, then K or p). Nothing stronger, weaker or missing |
| 1b Long's own proof | CORRECT AFTER REPAIR (four small slips in the paper, below); none hurts Theorem A |
| 2 Case 1 | CORRECT: labels 0..2M-2 < K, 4M-1 different names, exactly P926's grid |
| 2 Case 2 | CORRECT AFTER REPAIR (wording R1): same 17 points, 16 members, 35 signs in P926's order |
| 2 Case 3 | CORRECT: folded window, 15 signs, order of points right for both kinds of word |
| 2 passage "density" to table; small and non-abelian G | CORRECT |
| 3 Addition (only "free") | CORRECT AFTER REPAIR (wording R2) |
| 4 Lemma GP | CORRECT, all six kinds, also non-abelian; \|G\| >= 2 is enough |
| 5 Finite Lemma F2 | CORRECT, own program and own proof checker |
| 5 the file z2.drup itself | NOT CHECKED (not in my folder; I made and checked a proof of my own) |
| 6 last sentence of Theorem A | CORRECT AFTER REPAIR (wording R3) |

## Slips in Long's paper
1. Theorem 3.1 does not demand d != 0 or different terms, so as printed it is empty (d = 0). Use the whole-number version on [T]^2 with d != 0; then the k terms are different in Z_T.
2. Labels "up to a+b+2d" must be 2(k-1)d, and they may wrap round: the subgrid is the table in Z_K with K = order of d, and K >= k because the terms are different. The theorem as stated (with K) is right; the proof's comparison with whole numbers is not.
3. "exp(c sqrt N)" must be exp(c sqrt(log n)).
4. Definition 3.2: the index sets must be non-empty. Corollary 3.5 does give the same subspace for every factor.

## Repairs for P928
**R1**, Case 2. Old: "Lemma GP below in place of 2(a); 2(b), (c) unchanged. Lemma H (for words of length m, with m >= the N of that lemma; ...)". New: "Lemma GP below in place of 2(a); 2(b), (c) as there, for the 3p^m points of this table. Lemma H (m >= its N for 2^35 colours; this N does not depend on p and also serves Case 3; ...)".
**R2**, Case 3. Old: "two real triangles that do not cross and share no edge have common heights". New: "two real triangles whose closed cones meet at most in the ray of one shared corner (this is what 'do not cross, share no edge' means here) have common heights: modulo that ray the cones are pointed and meet only in 0, so a linear function separates them strictly".
**R3**, Theorem A. Old: "So the circle-free part, and also the part with common heights, of a group table has o(|G|^2) members." New: "So the largest circle-free family of members, and also the largest one with common heights, has o(|G|^2) members, uniformly in G and in the choice of the points." Add to Words, after "Common heights => circle-free": "(also free: if p' = lam p were two names on one ray, a member with p only and one with p' only would give lam h_p < h_p' < lam h_p)".
Optional: Lemma GP, "|G| >= 3" can be "|G| >= 2". Case 1 uses k' beside k; another letter is clearer.

## Computer results (own programs f2.py, rup.cpp, ctl.py)
- 221,760 + 720 + 210 = 222,690 clauses; 390 classes, none its own negative. **Unsatisfiable** (CaDiCaL, Glucose). Proof of 2,671 steps accepted by my checker; a broken proof is refused.
- Satisfiable: no equal windows; step 10 only; step 01 only; crossings allowed; no three-term relations. Any 7 windows: unsatisfiable (8 of 8); any 6: satisfiable (28 of 28). The three named members alone suffice.
- New remark: four equal windows with step 10 and four with step 01, without equality BETWEEN the steps, is already unsatisfiable.
- Control, exact: 60 random real Z_2 x Z_2 tables: all relations hold; no-crossing rules agree with a separate exact crossing test on 7,200 pairs (1,447 cross).
- Names of points, members, windows from words: right for p = 2, 3, 5, 7, 11 (200 words each). 17 points: 2,135 classes, as in P926.

## What was read
Long: full text of all 9 pages, sections 2 and 3 line by line. Not read: the theorems he cites (Furstenberg-Katznelson, density Hales-Jewett, Pyber). P926's 17-point unsatisfiability was taken as given; Lemma H and section 2 were read again: no error. P922: section 1 only. P924: definitions and Theorem G only.

# Item 7: /tmp/t.tex, Theorem 10 (multiplication tables)
**The theorem is right and Long is quoted correctly; the sentence on different rays is right and complete. The shortened proof has one real omission (the small movement is never mentioned) and is CORRECT AFTER REPAIR.** Lemma 7 is stated only for the 4m-1 points of a grid, but its second half works for any finite circle-free family with different rays.
**S1 (needed), after "... $b_x$, $c_y$ are corners of one triangle."** Add: "Hence, as in the second half of the proof of Lemma 7, after a small movement any four of the $3p^m$ vectors are independent, every three triangles still have common heights and no two cross."
**S2 (needed), choice of m.** Old: "and $m$ large." New: "and $m=N$ from Lemma 6 for $r=2^{35}$; this $N$ does not depend on $p$ and serves for $r=2^{15}$ as well." (Words must have the length for which the lemma is applied.) In the case p = 2, old: "Lemma 6 with $r=2^{15}$ gives", new: "Lemma 6 gives".
**S3 (needed), Lemma 11: the windows and their order are not listed.** New, before the lemma: "the eight folded windows, points in this order, are $a_{(0,z)},a_{(1,z)},b_{(0,x)},b_{(1,x)},c_{(0,y)},c_{(1,y)}$ and $a_{(z,0)},a_{(z,1)},b_{(x,0)},b_{(x,1)},c_{(y,0)},c_{(y,1)}$ with $x,y\in\{0,1\}$, $z=x+y$ mod 2."
**S4 (needed for the last remark).** Old: "The circle rules are not used here: in tables of $\mathbb Z_2^m$ a dense set of triangles already contains two that cross or share an edge." New: "The circle rules are not used here. Two triangles that neither cross nor share an edge have common heights (modulo a common corner their cones are pointed and meet only in 0, so a linear function separates them), and this suffices for the movement. The table of $\mathbb Z_2^n$ contains neither the table of $\{0,1,2\}$ in $\mathbb Z_K$, $K\ge3$, nor that of $\mathbb Z_p^m$ with $p$ odd. So for large $n$ every dense set of triangles of the table of $\mathbb Z_2^n$ contains two that cross or share an edge." (Reason: equal labels at (0,1), (1,0) force equal labels at (0,0), (1,1). Brute force for n = 3: 0 copies.)
**S5 (clearer), first case.** Old: "With $j=x+1$, $k'=M-y$ this is". New: "With $j=x+1$, $l=M-y$ and the label $s$ written as $a_{s-M+1}$ this is".

# Item 8: the remark on dimension five
**Right; CORRECT AFTER REPAIR of wording.** The squared distance from a point, and the square of a line's equation, are linear functions of the image, >= 0, and vanish only at that point / those three points. The three images are independent (three different points of a parabola). Two lines share at most one point, so no common edge. Two words are missing: the set must be finite, and the polytope has dimension five only if the points do not all lie on one conic.
Old: "the points of a plane set become vertices of a convex polytope in $\mathbb R^5$, and every line with exactly three points of the set gives a triangular face, since the square of its equation vanishes only there." New: "the points of a finite plane set, not all on one conic, become the vertices of a convex $5$-polytope, and every line with exactly three points of the set gives a triangular $2$-face, since the square of its equation is a linear function of the image points, is never negative, and vanishes only at these three."
**Exact test (dim5.py, whole numbers), points (x, x^3), x = -m..m, all m = 1..30:** every point is a vertex; every line with exactly three points gives a triangle; no two share an edge. Number = floor((m^2+1)/2), about n^2/8 (m = 30: 450 with n = 61). Dimension 5 for m >= 3 (tested to 30), only 2 and 4 for m = 1, 2. For m = 3, 4, 5 all facets were also found separately by brute force (10, 26, 50), and each of these triangles is an intersection of facets.
Not checked: the count 1 + floor(n(n-3)/6) in Burr, Gruenbaum, Sloane, and what Dobbins and Lee do.
