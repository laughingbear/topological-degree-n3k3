# B425: cold reading of P902 (with P822 sections 2-5, 7)
**Result: Lemma C and Theorem 3 are CORRECT. No gap that changes a statement; five short sentences should be added (R1-R5). No counterexample to Lemma C.** I derived every step below myself unless marked "read" or "not checked". A test is not a proof.

| Statement | Verdict |
|---|---|
| P822 cells turn positively, Lemma 1 formulas and signs | CORRECT (7 determinant identities symbolic; inequalities by hand) |
| P822 Lemma 2 far/near | CORRECT (all residues mod 3 by hand for rule 3; rule 2 by program only, m <= 9) |
| P822 border G, Lemma 3, Lemma 4, Lemma 5 | CORRECT |
| P822 s.7: B_jC_(k+1) is an edge exactly if switched; count of free cells | CORRECT |
| P902 2(a) G and corner set do not depend on switches | CORRECT |
| 2(b) move to w = 1 | CORRECT (one eps for all choices, since they are finitely many) |
| 2(c) G star-shaped, body(T) = body(p*G) | CORRECT AFTER REPAIR R1 (one sentence) |
| g <= 8m/3 + 2 | CORRECT |
| Lemma C, Step 1, counts 10g-12 and 12g-16 | CORRECT |
| raising a corner | CORRECT |
| Step 2, polygon with straight corners | CORRECT AFTER REPAIR R2 |
| Step 2, v on a coordinate plane | CORRECT |
| Step 2, "fill exactly the space between" | CORRECT AFTER REPAIR R3 |
| no double edges, degree count, end at an octahedron | CORRECT |
| total <= 72g - 124 < 73g | CORRECT |
| Section 4: one X, one Z, different triangulations | CORRECT AFTER REPAIR R4 |
| n <= 195m + 146, c = 8*10^-6, n in between | CORRECT (1/(3*195^2) = 8.77*10^-6) |
| Remarks 1, 2, 3 | CORRECT (3: see R5) |
| Literature sentences (book Thm 8.4.2(3), p. 398, NSW Cor. 4.11, Chazelle-Shouraboura) | NOT CHECKED |

## Repairs
**R1 (2(c), last step).** Positive turning plus cover number 1 gives "one point" only for general rays. Add: if a ray met G in two points x, y, the triangles at x cover all directions near it (the link of x is a closed curve and all signs are positive), and so do those at y; general rays nearby would meet G twice.

**R2 (straight corners).** "Can be cut by diagonals" is the textbook statement for polygons without straight corners. Add: first triangulate the polygon spanned by the true corners. Then insert the straight corners one by one; each lies inside a border side of exactly one present triangle and cuts it in two. No triangle is flat. For k = 3 there is no straight corner, because the area is positive.

**R3 (filling in Step 2).** Knowing that v is below every plane of Delta shows directly only that each v*d turns positively. Add: let St be the triangles at v. The sum of the v*d and the chain 0*Delta - 0*St have the same border Delta - St, so they cover every general point equally often. 0*Delta and 0*St each cover a point at most once, and the sum of the v*d never covers negatively. So the v*d do not overlap, St lies nowhere outside Delta, and they fill exactly the space between. Delta and St meet only in their common border: a point of St off the border is an inner point of the ball 0*St + v*Delta, so it has a covered full neighbourhood; a second sheet of Delta through it would give double cover. Hence only common faces are shared.

**R4 (count of points).** n <= g + 72g uses that every corner of T lies on G; the page does not say it. True: B_j and C_k lie on left or bottom triangles. A_i with i < 0 has a near right triangle with number i+1, A_i with i >= 0 has the near top triangle with number i (Lemma 2(c), (d)). So N_i is never empty and A_i is on G. (Without this, n <= |corners of T| + 72g <= 73(8m/3+2) gives the same bound.)

**R5 (Remark 3).** Say why the members lie in T: a triangle of K without o lies in T, since G is the border of T. Every corner is again on G and Lemmas 3 to 5 cover rule 2.

## Points looked at for a counterexample
Straight corners; k = 3; v on a plane with k = 4 (each side then has exactly one other neighbour, because v is an inner point); a or b on an axis; two half-axes in one triangle; a diagonal equal to an old edge (impossible: both would be the shortest arc, and the diagonal runs inside the star of v); S a tetrahedron (impossible: six axis corners always present); triangles almost 180 degrees wide seen from p; tops of cut polygons (no straight corners, as the cutting lines run right through). None fails.

## Tests (own programs, fractions only)
- `lemC.py`: 1,578 random star-shaped surfaces, g = 4 to 20, random heights up to ratio about 1000, random flips; edges up to cosine -0.99998 seen from p. Removal order: smallest degree, random of degree <= 6, or fully random (g <= 10, k up to 13). Straight corners 15,161; removals on a plane 37,531, of these 16,718 with k = 4; k = 3: 2,664. Checked: every triangle in two tetrahedra or on the border, all positive, exact volume, octant rule, no double edge, counts. No failure. Largest (new points)/g = 28.5.
- `thm3.py`, `thm3b.py`: rule 3, m = 5, 6, 7, 8, 9, 10, 12 (free switches 1, 3, 5, 8, 12, 16, 27), all 2, 8, 256 choices for m = 5, 6, 8 and 4 to 6 choices otherwise; also M = 3 for m = 5. For every choice: same G, same corners, volume of T = volume of p*G, edge test. T with Z checked in full for up to 4 choices each. m = 13 (33 switches, 10 choices) without Z. Rule 2: m = 3, 4, 5, 6, 8, 9 in full. No failure. My point numbers (e.g. 325 at m = 5) differ from the page (232) because the axes and removal order differ.
- An early version of my program added unused points and failed its own count test; repaired, all numbers above are from the repaired version.

## Overstatements
- None in the theorem. "2^(order n^2)" is right given the quoted upper bound, which I only know as a textbook fact.
- "Best before" and "already answered" rest on literature that I did not check.
- Section 5 calls its tests "for all sizes run"; that is fine, but the full check of T with Z is for a few choices only.
