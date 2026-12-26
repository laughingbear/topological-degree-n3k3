# REPORT B224: cold reading of P707 (text of P707 only)
Overall: I could not break it. GIVEN rules (i)-(iii) (P692, trusted) the proof stands, with one repair to the text: section 6 (P) must say that the signs
are signs of determinants of real vectors in R^4 (Grassmann-Pluecker relations). From the rules (i)-(iii) alone, as (P) is worded, six patterns are not contradictory.

| item | verdict | reason |
|---|---|---|
| (1) section 6 (P), 134 patterns | CORRECT WITH REPAIR | own program: 134 of 134 impossible, with vector relations. Wording false without them for 0,1,3,4,5,105 on real shapes |
| type table 684 of 2,200 | NOT CHECKED as a number | the 2,200 labels are not defined in the text; I built my own table instead |
| (2) Lemma L' | CORRECT | all three counting steps rederived; no bound on the degree is used |
| (3) H2', open ends, section 10 | CORRECT | statement is what section 7 needs; own dynamic program: least total 10.1 with cost 20 per open end |
| H1 | CORRECT | own dynamic program: least total 10.1, so F >= 1/10 |
| (4) tests on real shapes | CORRECT but weak evidence | they test geometry and sign rules, not H1/H2' nor rules (i)-(iii) near the extreme |
| section 7, constant | CORRECT WITH REPAIR | 2.23e-14 needs R71 (trusted); 1.49e-14 without it |
| section 3, E1-E6, R5, R6; section 4, F, 283 | CORRECT | rederived by hand |
| section 5 | CORRECT | rederived |
| section 2, rules (i)-(iii) with 4.8, 36, 6144*2^L | NOT CHECKED | only cited; everything rests on them |
| R71 (N >= V^2/4), 12d <= 2V^2-7V | NOT CHECKED | only cited |

## (1)
Geometry used: all edges present => every 6 corners split 3+3, so every other corner lies beyond exactly 2 of the 5 faces of a 5-set; plus the
three-term relations of real points. A fact (T,B) is used only if B is forced for EVERY possible unnamed corner, T+B named, p or q in it, |B| <= 8, and P2'.
Result (src/sign4.py): 134/134 impossible; largest B used 6. Control: of 693 cases with one listed object dropped, 624 become possible.
Without vector relations (src/sign2.py) only 8 of 134. On real shapes with 8 to 11 corners (own generator) patterns 0,1,3,4,5,105 occur such that a
sign assignment obeys every allowed fact and label; it breaks only the vector relations. So a reader who takes (P) literally cannot reproduce it.
Not explained in section 9: that vector relations are used; the last column is announced but empty in all 134 rows; that `surf` also means clean.
## (2)
b <= 2|R|-4 needs only that p's have three neighbours in R in the planar link of q; |R| = 3+L. T+B minus p,q has at least 3 ring corners, except
p q c c', which P2' handles. Two disjoint connected parts that both hold c1,c2,c3 share the one glued triangle c1c2c3, so a third is impossible.
## (3)
Own type table with free signs on glued triangles (parity of p,q,t is NOT implied inside a part with 2 or more open ends; I did not assume it).
Closed 5,908 states, open 6,204, both reach a fixed point at 10.1. All trees of all sizes are covered. Runs without groups of patterns diverge, so the program does feel them.
Parts with many open ends, empty parts (nothing left: F >= -10 - 2.1 per free face), one-tetrahedron parts and k = 4 are covered. Section 10 (a), (b), (c) rederived: no gap.
## (4)
In real shapes every geometric occurrence can be asked for ALL signs at once: 0 of 5,098 (4,666 with 10 corners, 432 with 12) survive. That supports (P); it says nothing on rules (i)-(iii).
Occurrences came from 61 and 2 patterns; shapes near the moment curve dominate.
## Constant
See CONSTANT.md. L0 = 8, s0 = 7, A1 = 1,774,190,592, factor 1.118982e12; eta >= 2.234e-14 with R71, 1.489e-14 without.
N >= V^2/4 should read N >= V^2/4 - V/2 if #degree-3 <= V^2/4 is what R71 says; harmless for V >= 10^6.
Files: src/, out/, NOTES.md, CONSTANT.md.

## Second task
Program: src/ratios.py (all ratios), src/cap.py, src/tcap.py (sizes of B). A1(L0) = 12288 * 2^L0 * (4+L0)(5L0+7).

### 1. Why the values differ
| pair | factors | product | true ratio |
|---|---|---|---|
| B 6.364e-14 / D 2.234e-14 | L0 7 not 8: 2 * 12/11 * 47/42; s0 6 not 7: 7/6 | 2.8485 | 2.8485 |
| B 4.243e-14 / D 1.489e-14 (both without R71) | the same four | 2.8485 | 2.8485 |
| D 2.234e-14 / D 1.489e-14; B 6.364e-14 / B 4.243e-14 | N >= V^2/4 against V^2/6: 3/2 | 1.5 | 1.5 |
| D 2.234e-14 / C 2.293e-15 | 8/4 (half of eps N kept back for a positive term in V) * 9/8 (allowance for "1+o(1)") * 390.1/90.1 (loss per tetrahedron of Z: eps+4D+31L, L = 10, against eps+4D+10) | 9.7417 | 9.7417 |
| B 6.364e-14 / C 2.293e-15 | the four of B/D and the three of D/C | 27.749 | 27.749 |
| "numbers of the brief" 2.626e-14 / D | eps 3/25 not 1/10: 1.2 * 12288/12544 (rule iv) * 90.1/90.12 | 1.1752 | 1.1752 |
Left over: below 4e-8 (the terms 221, 283, 6000). Nothing is unexplained.
- **A (B217/B218):** no number, a formula; valid but coarser (positive V-term allowed, 31L instead of the exact weights). C is this formula with numbers.
- **B (B221):** right formula, WRONG INPUT for this list. Section 9 has pattern 104 with 10 ring corners and 7 tetrahedra (the only one with either), so with the sizes of the list L0 = 8, s0 = 7. 6.36e-14 and 4.24e-14 do not follow from B's calculation for this list.
- **C (B222):** right inputs, VALID BUT COARSER. The V-term in sum F is -16.4V, so 2 and 9/8 are not needed; the least weight of a fan triangle is -2.1, so 31L is not needed.
- **D (main window):** right inputs, right formula; equals my CONSTANT.md.

### 2. The N line
E3 <= V(V-3)/4 gives N = V(V-1)/2 - E3 >= V(V+1)/4 > V^2/4. No loss in V. (My "-V/2" in CONSTANT.md item 9/11 and in the table above came from not knowing the exact form of R71; it is withdrawn.)
Without R71: N >= V^2/6 + V/2. No loss either. The V-term of sum F is negative. So if rules (i)-(iii) hold for every V as written, no V0 appears in section 7.
"For every V >= 6": holds. The bound 12d <= 2V^2-7V (cited) gives eta >= 7/(12V), more than 5.8e-7 below 10^6 corners, far above 2.2e-14. My own refutations need it for V <= 12 only (they assume at least one unnamed corner; eta >= 0.048 there).

### 3. Is the value settled?
**Yes as arithmetic: with the sizes of section 9 it is 1/6 - 2.2e-14 if R71 is accepted as cited, and 1/6 - 1.4e-14 without R71; both rest on rules (i)-(iii) with their numbers and on 12d <= 2V^2-7V, which are only cited in P707 and were not checked by me.**

### 4. Text for the repair
**For section 6, after (P):**
> *Signs.* Corner c has position x_c in R^4 and image w_c in R^4 (a vector; only its direction counts). Write X_c = (1, x_c) in R^5, g(abcde) = sign det(X_a,X_b,X_c,X_d,X_e), chi(abcd) = sign det(w_a,w_b,w_c,w_d); general position makes all of them +1 or -1, and exchanging two entries changes the sign. In the 4-simplex S = (s_0,...,s_4) the face opposite s_i has the sign (-1)^i g(S) chi(S without s_i) (one common sign for the whole shape is fixed by d > 0).
> The unknowns are the signs chi of all 4-sets and g of all 5-sets of named corners. Besides rules (i) to (iii) and the labels, the following relations, true for all real points and vectors, are used.
> (V) *Vector relations.* For any six different named corners a,b,c,d,e,f: [abcd][abef] - [abce][abdf] + [abcf][abde] = 0 with [abcd] = det(w_a,w_b,w_c,w_d). Hence the three signs chi(abcd)chi(abef), -chi(abce)chi(abdf), chi(abcf)chi(abde) are not all equal.
> (G1) *Point relations.* The same for the X_c with three common entries: for seven corners a,b,c,d,e,f,h the signs g(abcde)g(abcfh), -g(abcdf)g(abceh), g(abcdh)g(abcef) are not all equal.
> (G2) *All edges present.* For six corners s_0,...,s_5 exactly three of the six signs (-1)^i g(S without s_i) are positive (every six corners split 3 + 3).
> (G3) For ring corners c, c', c'' in circular order g(p q c c' c'') = +1.
> *Which facts may be used.* Corners x, y lie on the same side of T if g(T,x) = g(T,y). A corner e outside the named ones is added with unknown signs g, subject to (G1), (G2) and to the stated surface, fan and ring-ball tetrahedra (which have no corner, exactly p or exactly q, exactly p and q beyond them). A fact (T,B) is used only if, in the given arrangement of the named corners, these relations force every such e to the side of T away from B.
> (P) then reads: *each pattern and each excluded type contradicts rules (i) to (iii) together with (V), (G1) to (G3)* for facts (T,B) ... (continue as before).
> The relations (V) cannot be left out: for patterns 0, 1, 3, 4, 5 and 105 there are real shapes with a sign assignment that obeys all allowed facts and labels and violates only (V).
Lemma L' is not changed: if no fact of the occurrence were bad, the determinants of the real points and vectors would satisfy everything.

**For section 9, replacing the sentence on the columns:**
> Columns: number | ring corners | tetrahedra (a,b,c,d in circular order; ac a side of the fan at q, bd of the fan at p) | objects. `S c c'` = c and c' are neighbours on the ring, so p q c c' is a surface tetrahedron. A mark p3(2,4) also gives the ring sides 2 3 and 3 4. No other ring sides are given; between other corners unnamed ring corners may lie. (The former fifth column is empty and is dropped.)
> `surf-p0.1.4` = 0 1 4 is a clean triangle of the fan at p and p 0 1 4 is a surface tetrahedron (so its sign is positive: kind 5 or X). Every listed triangle is a free triangle of the tree. Every triangle that is glued inside the pattern follows from the tetrahedra; free triangles that are not listed carry no condition.
> A surface tetrahedron p q c c' enters with its positive sign only if a listed triangle contains c and c' (P2').

**|B| recorded?** Yes for the 134 patterns: the program keeps every fact it hands to the solver (also those not needed in the end). Largest |B| = 6; rerun with the bound |B| <= 6 built in: 134 of 134 impossible. Type table: T + B lies inside the six corners p,q,a,b,c,d, so |B| <= 2 by size (the count on 1,500 random questions also gives 2).
So L0 = 6 is justified for MY refutations and MY type table, with which my H1 and H2' runs were made: A1 = 290,979,840, eta >= 1.36e-13 with R71, 9.08e-14 without. A rerun with |B| <= 4 built in also refutes all 134.
Limits: this is one program by one reader, solver verdicts without DRAT files, and it says nothing about the B's in the earlier programs. I do not propose it for the theorem.
