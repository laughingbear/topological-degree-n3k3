# B546: cold reading of PART2.md and FAILED-IDEAS.md (Addendum 55, part 2)
Reader B546 (Claude), 2026-12-25. I did not write the drafts. No human has checked this.

**Verdict: READY AFTER REPAIRS (both files).** No theorem of PART2 falls. 11 serious findings, 19 small ones. Every old text below was checked by program to occur exactly once in its file.

**B3:** the final count and its constant are right. **B4.1:** the statement is right, the new proof has one gap (finding 7), closed. **B5.2:** both directions right; the added sentence on three triangles is false when two of them cross (finding 5). **FAILED-IDEAS table 1:** rows 9, 11 and 21 say something false or stronger than our pages, row 12 is not proved.

## Findings
### 1. SERIOUS, FAILED-IDEAS.md
Row 9 is false as written, and it contradicts P824 (table line 2a: random parts of size rV "keep only a share r"). A triangle survives with chance r³, the comparison size is (rV)², so the share εn² becomes r·ε. The two pages also prove different statements, with one reader each.

Old:
```
The formulas are true. But a random part of r·V corners has the same share of members as the whole, up to lower terms. So the average cannot see whether the share is zero. | PROVED, two readers (P692, B188; P824, B343) |
```
New:
```
The formulas are true. But a random part of r·V corners keeps each triangle with chance about r³, and it is compared with (r·V)². So a share ε of V² becomes a share of about r·ε. Random smaller parts look thin even if the whole is dense, so an average over them cannot see whether the share at the full size is zero. | PROVED, one reader each (P692, B188; P824, B343) |
```

### 2. SERIOUS, FAILED-IDEAS.md
Row 11, two errors. (i) P674 (and ledger R24) shows 84 patterns only: at most 7 triangles on at most 3 more points than triangles. "That counting allows" is more. (ii) The sentence on group tables says the opposite of P928: large pieces of group tables ARE forced in dense parts of tables, and Theorem A of P928 shows they cannot all be circle-free. Convex are the forced patterns of ALL dense families, as far as they were built (P928 section 0, items 2 and 3).

Old:
```
Every pattern with at most seven members that counting allows occurs in a convex shape. The patterns that tables of finite groups force to appear are all convex. | EXACT and PROVED, one reader (P928, B447; see the addendum on complete grids) |
```
New:
```
All 84 patterns of e ≤ 7 triangles on at most e + 3 points, no two triangles with a common edge, occur in convex shapes. The patterns that are known to appear in every dense family were convex in every case that we built (up to 48 points and 45 triangles). A longer list is not excluded: in tables of groups large forced patterns do give a contradiction (see the addendum on complete grids). | EXACT (P674; P928, B447) |
```

### 3. SERIOUS, FAILED-IDEAS.md
Row 12 stands in the table "proved or exact", but the failure needs order m² for all sizes, and that has no proof (B381, repair R1, says so; row n of Table 2 says so too). Say so in the row, or move it to Table 2.

Old:
```
The honeycomb rule changes no diagonal back and has about m²/32 triangles. | EXACT to m = 222, no proof for all sizes (P864, B381) |
```
New:
```
The honeycomb rule changes no diagonal back and had about m²/32 triangles at every size that we ran. If it does so for all sizes, the idea is dead; that is not proved (this row belongs to Table 2 in the strict sense, see row n there). | EXACT for 580 pairs of parameters up to m = 138 and for m = 222, no proof for all sizes (P864, B381) |
```

### 4. SERIOUS, FAILED-IDEAS.md
Row 21, last sentence: too strong. P924 C and Part 2, B6.1 give only: if convex shapes have o(n²), so do patchworks with a fixed number of layers. The bound has a factor 4 and more, so a larger constant share is not excluded.

Old:
```
Nine points, exact: a patchwork with a circle exists. And patchworks cannot give a larger share of n² than convex shapes. |
```
New:
```
Nine points, exact: a patchwork with a circle exists. And if convex shapes have only a vanishing share of n², so have patchworks with a fixed number of layers. (That their share is never larger is not shown.) |
```

### 5. SERIOUS, PART2.md
B5.2, the sentence on k = 3 is false as written, because the theorem allows triangles that cross. Example (own program t2.py): (−1,−1,0)(1,−1,0)(0,2,0); (0,−.5,1)(0,.5,1.1)(0,0,−1); (10,0,0)(10,1,0)(10.3,0,1). The first two cross, so no common heights; and no viewpoint sees a circle (only w = 0 is possible). P866 assumes that no two cross; P922 allows "v = 0: then two of the triangles cross". The theorem itself is right; I derived both directions again.

Old:
```
For k = 3 this means that from some viewpoint the three triangles overlap in a circle: 1 before 2, 2 before 3, 3 before 1 (see Addendum 52).
```
New:
```
If k = 3 and no two of the triangles cross, this means that from some viewpoint (a point or a direction) the three triangles overlap in a circle: 1 before 2, 2 before 3, 3 before 1, or the other way round (see Addendum 52). If two of them cross, there are no common heights either, but a viewpoint need not exist.
```

### 6. SERIOUS, PART2.md
B4.1: "false" is stated as a fact. What exists is a machine check at finitely many sizes; the text itself says that no proof for all sizes is written. B381 asked for exactly this repair (R1).

Old:
```
Without heights the statement is false. There is a rule, the *honeycomb*, for a sequence of divisions of a polygon in which no diagonal comes back after it was removed, and which shows about m²/32 triangles, no two with two common corners. It was checked by three programs for 580 pairs of parameters up to m = 138 and for m = 222. A proof for all sizes is not written. So a proof must use that the heights move at constant speed.
```
New:
```
Without heights the statement is most likely false. There is a rule, the *honeycomb*, for a sequence of divisions of a polygon in which no diagonal comes back after it was removed, and which showed about m²/32 triangles, no two with two common corners, at every size that we ran: three programs, 580 pairs of parameters up to m = 138, and m = 222. A proof for all sizes is not written. If the rule holds for all sizes, a proof of the statement must use that the heights move at constant speed.
```

### 7. SERIOUS, PART2.md
B4.1, gap in the proof written for this draft (the statement is right). The shape gives times θ = β/(α + β) between 0 and 1 only, but in the polygon form a triangle may occur at any real time. Also missing: general position. One sentence closes both; I derived it and tested it (60 random polygons with 5 to 9 corners: triangles occurring at any real time = faces of the shape without u and v, 60 of 60).

Old:
```
Read backwards, every polygon with heights gives such a shape.
```
New:
```
So the heights are (1 − θ)s + θt with 0 < θ < 1, and these have the form s + θ·d. Read backwards, let a polygon with heights s + θ·d be given. Each occurring triangle occurs on an open interval of times, so there is a number T such that all of them occur at times between −T and T. Take the points (z_i, s_i − T·d_i, s_i + T·d_i) and the two directions u, v. The time θ′ = (θ + T)/(2T) lies between 0 and 1, and (1 − θ′)(s − Td) + θ′(s + Td) = s + θd. So all these triangles are faces of the shape. All conditions are strict, so the points can be moved a little into general position.
```

### 8. SERIOUS, PART2.md
Literature: contradicts lit/LIT.md. For B1 (tower), B4 (polygon with moving heights) and B9.1 (null faces) short searches WERE made on 2026-12-25.

Old:
```
No literature search has been made for the statements of B4.
```
New:
```
For the polygon with moving heights a short search was made on 2026-12-25 (two web searches, one OpenAlex search, 15 titles): we found no earlier source; the search was short. Work on divisions that change with time or weights exists (Edelsbrunner and Shah 1996; Vigo Anglada, Pla, Cotrina 2002; Kaplan, Rubin, Sharir 2010); by title, none counts edge-disjoint triangles.
```

### 9. SERIOUS, PART2.md
Same point, for B1 and B9.1.

Old:
```
- **B1, B2, B3, B5.1, B5.4, B5.5, B5.6, B6, B7, B8, B9, B10:** no literature search has been made for these statements.
```
New:
```
- **B1:** two web searches and one OpenAlex search (20 titles) on 2026-12-25: we found no earlier source; the search was short.
- **B9.1:** only one web query has been made for this statement; it found nothing.
- **B2, B3, B5.1, B5.4, B5.5, B5.6, B6, B7, B8, B9.2, B9.3, B10:** no literature search has been made for these statements.
```

### 10. small, PART2.md
Databases: LIT.md also names Google Scholar and X as never searched.

Old:
```
- MathSciNet has never been searched. zbMATH was not searched for the statements of this part.
```
New:
```
- MathSciNet and Google Scholar have never been searched. zbMATH and X were not searched for the statements of this part.
```

### 11. SERIOUS, PART2.md
B5.4, last remark: P823, corollary (ii), has a condition that is missing here.

Old:
```
if A and B lie in two planes of 4-space that meet in one point, and C is arbitrary, a family of faces abc has at most twice this bound.
```
New:
```
if A and B lie in two planes of 4-space that meet in one point o, o not in the hyperplane of a tetrahedron of the surface, and C is arbitrary, a family of faces abc has at most twice this bound.
```

### 12. SERIOUS, PART2.md
B10.1: the hypothesis is weaker than on P677, so the theorem is stated too strongly. On P677 the walls, the pieces and condition (H) are asked in the square of side 2 with the same centre; only the members lie in the unit square.

Old:
```
Suppose that in the unit square every convex arc of length l crosses at most ρl + c_0 walls of P, and at most as many of P′, with ρ ≤ C_1n. Then for every κ > 0 a family has at most κρn + C(κ, C_1, c_0)·n members with their place in that square.
```
New:
```
Take a unit square and the square of side 2 with the same centre. Suppose that in the larger square every convex arc of length l crosses at most ρl + c_0 walls of P, and at most as many of P′, with c_0 ≥ 1 and ρ ≤ C_1n. Then for every κ > 0 a family has at most κρn + C(κ, C_1, c_0)·n members with their place in the unit square.
```

### 13. small, PART2.md
B3, consequence for boxes: two conditions of B383 are missing (no zero coordinates; the points all different).

Old:
```
with n = m^k points, G_1 diagonal as above, carries at most C·n^(2−1/k) members.
```
New:
```
with n = m^k different points, none with a zero coordinate, and G_1 diagonal as above, carries at most (10B + 1)·n^(2−1/k) members (take D = G_1; there are at most m^(k−1) chains). The other maps need not be diagonal.
```

### 14. small, PART2.md
B3, eigenvectors: a point with Da = a (up to a positive multiple) would have both neighbours in P and a zero coordinate. B383 counts it as a chain of one point. Without this the theorem is only narrower, not wrong.

Old:
```
A point set P splits into *chains* a, Da, D²a, … (longest runs inside P). R is the number of chains.
```
New:
```
A point set P splits into *chains* a, Da, D²a, … (longest runs inside P). A point that D only multiplies by a number is a chain of its own and counts as a point without neighbours. R is the number of chains.
```

### 15. small, PART2.md
B3, the quotient is defined only if no coordinate is 0.

Old:
```
Between the chains {D^i h} and {D^j h′} the quotient of the pair (i, j) is (d_l/d_l′)^(i−j) times a constant.
```
New:
```
The corners of this pair have both neighbours, so no point of their chains has a zero coordinate. Between two such chains {D^i h} and {D^j h′} the quotient of the pair (i, j) is (d_l/d_l′)^(i−j) times a constant.
```

### 16. small, PART2.md
B3, tag. The final count now has a reader who did not write it (B546, below).

Old:
```
(Lemmas 1 and 2: ONE READER or more; the count in this form was written down by that reader. See "Checks".)
```
New:
```
(ONE READER for the statement in this form; Lemmas 1 and 2, with a smaller constant, were read by more. See "Checks".)
```

### 17. small, PART2.md
B3, line in "Checks", to go with it.

Old:
```
the form for boxes was the solver's and was confirmed by B383.
```
New:
```
they were derived again by reader B546. The form for boxes was the solver's and was confirmed by B383.
```

### 18. small, PART2.md
B4.1, line in "Checks".

Old:
```
The written-out proof of B4.1 was made for this draft |
```
New:
```
The written-out proof of B4.1 was made for this draft and derived again by reader B546, who closed one gap (times outside 0 to 1) |
```

### 19. small, PART2.md
B0: the lifted points need not all be corners; then the monotony of L is used.

Old:
```
The points (p, h_p) lie in 4-space, and lower faces are faces of their convex hull.
```
New:
```
The points (p, h_p) lie in 4-space, and lower faces are faces of their convex hull. (Points that are not corners of this hull can be left out; L does not fall when n grows, see B2, step (3).)
```

### 20. small, PART2.md
B6: the proof uses that members of different pieces share no edge; the definition does not say it.

Old:
```
and its own family F_i of triangles that are lower faces of X_i for h^(i).
```
New:
```
and its own family F_i of triangles that are lower faces of X_i for h^(i); no two triangles of the whole union share an edge.
```

### 21. small, PART2.md
B8.1: the case γ_1 = γ_2 is not named.

Old:
```
gives (c_2 − c_1)χ < (γ_1 − γ_2)η, and χ ≥ t_1x > 0.
```
New:
```
gives (c_2 − c_1)χ < (γ_1 − γ_2)η, and χ ≥ t_1x > 0. So γ_1 ≠ γ_2.
```

### 22. small, PART2.md
B11: with the numbers of the table the quotient is 2.00 (n = 4), 1.79, 1.70, 1.57, 1.59, 1.44, 1.39, 1.47, 1.36, 1.34 (n = 16). It falls; it does not stay near 1.4.

Old:
```
The values stay near 1.4·n^(3/2).
```
New:
```
Divided by n^(3/2) the values fall from 2.0 at n = 4 to between 1.34 and 1.47 for n = 9 to 16.
```

### 23. small, PART2.md
Summary, item 3: same point as finding 6.

Old:
```
The only known pattern with order n² triangles in the version without heights cannot be carried out with heights in its natural order (the six-triangle theorem).
```
New:
```
In the version without heights we know one pattern that had a fixed share of n² triangles at every size that we ran. It cannot be carried out with heights in its natural order (the six-triangle theorem).
```

### 24. small, FAILED-IDEAS.md
Row 6: wrong pages. P704 is on the balance over all edges, P742 on the pair rule. The own families are on P671 and P680a (ledger L46).

Old:
```
Published; own exact families agree (P704, P742) |
```
New:
```
Published; own exact families agree (P671, P680a) |
```

### 25. small, FAILED-IDEAS.md
Row 7: "whatever the surface is" has no meaning here (the surface belongs to the point set). P665 speaks of every division of the points into two parts of a fixed least share, by a hyperplane or not. P665 and the ledger copy that I could read call the hand proof UNREVIEWED; I could not see what B201 read. Check the tag in the present ledger.

Old:
```
There are point sets in which every balanced cut crosses order n² pieces, whatever the surface is. |
```
New:
```
There are point sets in which every balanced division of the points, by a plane or not, cuts order n² pieces of the surface. |
```

### 26. small, FAILED-IDEAS.md
Row 17: wrong page. The numbers 24, 140, 760 and B249, B250 stand on P727.

Old:
```
24, 140, 760 in the runs. | EXACT (P743, B249, B250) |
```
New:
```
24, 140, 760 in the runs. | EXACT (P727, B249, B250) |
```

### 27. small, FAILED-IDEAS.md
Row 18: wrong page. The leaning family stands on P684 (sections 4 and 5); P687 is the Lean page.

Old:
```
| PROVED (P687, B180, B182) |
```
New:
```
| PROVED, one reader (P684, B180, B182) |
```

### 28. small, FAILED-IDEAS.md
Row 30: the arrangements are one planar set for each edge, with V − 2 points; they solve the counts and are not shapes. The second program confirmed all totals; the page says "PROVED/EXACT (two programs)".

Old:
```
Exact flat arrangements of V = 15, 21, 25, 31, 41 points meet every such count without the edge. |
```
New:
```
For V = 15, 21, 25, 31, 41 there are exact flat arrangements, one of V − 2 points for each edge, that meet every such count without the edge. They are solutions of the counts, not shapes. |
```

### 29. small, FAILED-IDEAS.md
Row 8: P824 excludes all sizes from 8 on by hand, and in the second kind of size 7 only the cases with at least 21 zeros had to be run. Signs of smaller determinants and weights that are polynomials are not covered.

Old:
```
All cases were run through: 10,737,573 for size 6, and 46,104,744 and 22,481,940 for the two kinds of size 7. |
```
New:
```
Sizes from 8 on are excluded by hand, sizes 6 and 7 by running through all cases that are left: 10,737,573 for size 6, and 46,104,744 and 22,481,940 for the two kinds of size 7. Not covered: rows that belong to tetrahedra, and weights that are polynomials in the entries. |
```

### 30. small, FAILED-IDEAS.md
Table 2, row j: the bound k − 3 and the edge in about 2V/3 tetrahedra stand on P742 (B260); P743 is on long edges (B261). The 2V/3 holds near 1/6 only.

Old:
```
so one needs an edge in about 2V/3 cells. Not disproved. | judgement on a proved bound (P743, B260, B435) |
```
New:
```
so near 1/6 one needs an edge in about 2V/3 cells. Not disproved. | judgement on a proved bound (P742, B260, B435) |
```

## Points without a replacement text
- Row 25 points to Part 1: the shape with V = 16 is there (Example 12.1).
- Row 24: the value 0.13952 and the safe run are in B210 (P701), found by B124; "oriented" is right. I read this only.
- B9.3, tag "EXACT, two programs" for the shapes on a round sphere: P688 has B187 only; NOTES names B213 for the largest. Not checked by me.
- B7, "in our data": the ATLAS copy that I could read (morning version) also lists random points on a round sphere up to 400 corners, with a floating hull. So "all convex shapes measured (up to 249 corners)" is not exact; say which families are meant. The numbers .034 and .040 are not in that copy.
- "What the failures have in common" is marked as a remark on P871 (GUESS); the draft says "a remark, not a theorem". Good.

## What I derived again, line by line
B0 (heights and shapes); B1 with all constants (Lemma 2 is not needed, Lemma 1 applies to each V_t; harmless); B2 steps 1 to 4 and both consequences, given the lemma; **B3 complete**; **B4.1 complete**; B4.2 with all class counts; B4.3, all five-corner steps A to F, and the place of M1 to M6 in the honeycomb (last one at place 3A + 5); the upper bounds of B4.5; B5.1; **B5.2 both directions**; B5.4; B5.5; B5.6; B6.1; B7; B8.1, B8.2, the sum in B8.3, B8.4, B8.5; B9.2; B9.3.

*B3 in short.* Gaps of at least θ·d_min give Λ ≥ 1 + 4θ, so κ ≤ 1/(12(1 + 4θ)) < 1/12. With two large terms the main parts of Σdt and Σt/d have opposite signs, and the rest is below Mθd_min/Λ and below Mθd_min/d_max². Three index sets of size 3 in five places need two common places. Ends of chains: at most 2R points, each in at most (n − 1)/2 members, so at most Rn. For l, l′ the whole number i − j lies in an interval of length 4·log(1/κ)/|log(d_l/d_l′)|, so it has at most B values. Each value has at most min(m_1, m_2) pairs. The sum of min(m_1, m_2) over unordered pairs of chains, a chain with itself included, is at most R·n. Ten pairs l, l′. Total (10B + 1)·R·n.

*B4.1, the count of members with u or v.* m even: at most m without uv and m − 1 with it. m odd: at most m − 1 without it and m with it. So at most m.

## Own programs (t1.py, t2.py, t3.py in this folder)
- The table of the 11 corners as printed in PART2.md: convex, 17 members, all occur, 51 different pairs, shortest interval 0.000235. Exact.
- (t3.py) The 19 members on 12 corners (data of check/fam.py, the same as r2_m12_19.json on the PC): convex, all occur, all pairs different. Exact.
- Polygon form against real shapes: 60 random polygons (5 to 9 corners), 0 differences (exact times, floating hull).
- B3, Lemma 1: 13,198 random cases, 0 violations, smallest quotient 5.3; the number of values i − j never above B. Floating.
- Two-row rule as printed: A = 1, 2, 3, 5, 7, 10. Exact, all right.
- Four triangles of B5.3: no common heights, every three have them (linear program). The counterexample of finding 5.
- B8.1: 452 crossing-free cases, B8.4: 1,119, 0 violations. Floating.

## Only read, compared with the page
B4.4 (three and four rows), B4.6, the second list and the 720 orders in B4.3, B6.2, the bound for small depth in B8.3, B9.1, B10.1, B10.2, the numbers of B11 against P684 and P1020. B8.4 and B8.5: the newer P942 on the PC says PROVED (1: B461); the machine copy in src/pages still says UNREVIEWED and is older.

## Not seen
I had no access to the project. So not compared: P864 (I used B381's report), the present ledger (I used a PC copy of the morning, which ends at row R77) and the present ATLAS; P650 series for row 22 only in part; P690/P691/P760 for rows 27 and 28 (row 27 agrees with P762; "33 of 45" is in the ledger only as "33 of 45 test shapes", without the size V = 11); P700 (row 31), P830 (row 16), P863 and P865 (Table 2 and row 3) only through P871 and the ATLAS copy. Matoušek 1992 not opened.
