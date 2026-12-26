# REPORT of reader B203: section 3 of PAGE-GRIDS.md (the bridge to gap 2), 2026-12-25

Cold review. I wrote none of the page. All programs named here are mine (folder `work/`), unless I say otherwise.
The exact words of gaps 1, 2, 3 (ROUND-LOG) agree with the working definition I had started with; no verdict changed because of them.
"M" = number of missing pairs. "All edges" = every two corners are joined (M = 0). "Shape without all edges" always means a real convex shape.

## 1. Verdicts
| item | verdict | reason in one line |
|---|---|---|
| 1a. Rigid pattern: edges of degree >= 10 have total degree o(V²) | **CORRECT** | exact degree count; needs only M = o(V²), not all edges |
| 1b. "Near 1/6 the rigid pattern follows from gap 1" (page and log) | **CORRECT for shapes with all edges; GAP for shapes near 1/6** | it uses E3 <= V(V-3)/4 (R71), proved for all edges only. Gap 3 is needed too, and it is no formality: with missing pairs R71 is really false (V = 10, M = 5, E3 = 20 > 17.5, real shape, 2.1) |
| 2. Lemma G1 | **CORRECT** (also for M = o(V²) after one line) | every line holds; a shorter proof gives more: typical grids have ALL named points different, for every size, second ring included |
| 3. Lemma G2 | **CORRECT with all edges, V >= 7; GAP for M = o(V²)** | uses rule R2, which fails as soon as one pair is missing (real shape, V = 8, M = 1). I add a five-line hand proof of the case of R2 that G2 needs |
| 4. Second ring | **CORRECT** (all edges, V >= 7) | w is not w'; w, w' are own points (count below; already for t >= 5); the 7 tetrahedra are all tetrahedra at ab, xy, yz; the 3 free pairs are right |
| 5. Avoiding missing pairs | M = 0: trivial. M = o(V²): **CORRECT WITH REPAIR in the rigid pattern; GAP in general (section 2 item 2 of the page)** | two own corners of the same row (or column) need the bound "degree <= 9"; the page's count for them is not right in general. x w', z w, w w' stay free |
| 6. Final claim | **CORRECT WITH REPAIR** | true for shapes with all edges, and it must say "for some t"; for real near-1/6 shapes gap 3 must be added and the three pairs left free (exact version in 2.6) |
| 7. Real shapes | **CONFIRMED** | all exact counts hold on the 12 record shapes and on all 431 shapes with 10 corners, 0 failures |

New proofs in this report (Lemma D, the short proof of R1, the two identities, the stronger G1) are **UNREVIEWED**.

**Beyond the task (file IDEAS.md, UNREVIEWED):** after the review I tested the star of one degree-9 edge with all rules that hold near 1/6. For shapes with ALL edges present every star that the rigid pattern needs is impossible in the sign model
(finite check, two separate programs, nine cases with verified DRAT proofs). If a cold reader confirms it, gap 2 is closed for shapes with all edges, without grids and without Ramsey. Gap 1 and gap 3 are not touched.

## 2. Arguments

### 2.1 Item 1: the degree count and where all edges are used
Let n_k be the number of edges of degree k, X = sum over k >= 10 of (k - 9)·n_k, low = 5n_4 + 4n_5 + 3n_6 + 2n_7 + n_8, and r = V(V-3)/4 - E3 (the room below the ceiling of R71).
- **Identity 1 (every shape):** low + 3M = X + 9V + 6r.
  *Proof.* The degrees add up to 6F and F = E - V, so the sum of (degree - 6) over all edges is -6V. Hence the sum of (degree - 9) is -6V - 3E. Split it into
  degree 3 (gives -6·E3), degrees 4 to 8 (gives -low), degree 9 (gives 0) and degree >= 10 (gives X). Insert E = V(V-1)/2 - M. QED
- **1a.** In the rigid pattern r = o(V²), low = o(V²), M = o(V²), so X = o(V²). For k >= 10 we have k <= 10(k - 9), so the edges of degree >= 10 have total degree
  at most 10·X = o(V²). Used: M = o(V²), E3 = V²/4 - o(V²), all but o(V²) of the other edges of degree 9. All edges present is not needed here.
- **1b.** With all edges present, R71 says r >= 0, so low = X + 9V + 6r is a sum of three terms >= 0. So "gap 1 closed" (low = o(V²)) and "rigid pattern" say the same thing.
  Also m_0 = o(V²) (nearly every tetrahedron holds a degree-3 edge), by Identity 2 below.
- With missing pairs, gap 1 gives only E3 >= V²/4 - o(V²) and E3 = V²/4 + X/6 + o(V²). Nothing proved stops X from being of order V²: the triangle count allows E3 up to V²/3.
- **Identity 2 (every shape in which no corner has only 4 neighbours):** N_1 + 2N_0 + 2m_0 + 2M = 4r + N_3, where N_j = number of degree-3 edges with exactly j link sides of degree 3.
  *Proof.* 3E3 = F - m_0 + m_2 and the sum of j·N_j is 2m_2; so N_1 + 2N_0 - N_3 = 2E3 - 2m_2 = 2F - 4E3 - 2m_0; insert F = V(V-3)/2 - M. QED
- So **E3 > V(V-3)/4 exactly when N_3 > N_1 + 2N_0 + 2m_0 + 2M.** With all edges N_3 = 0 (rule R1).
- **R71 is false for shapes with a few missing pairs (EXACT, two separate programs):**
  - V = 10, M = 5, E = 40, F = 30, **E3 = 20 > 17.5**. Every tetrahedron holds two degree-3 edges, every degree-3 edge has three link sides of degree 3, all other edges have
    degree 6, every corner misses exactly one corner (missing 03, 17, 29, 45, 68). Corners 0..9:
    (-209429,-212940,4601,-7672), (125894,271031,63219,-108571), (-215008,-72808,11307,129932), (122266,30882,-175938,-16179), (-16864,149441,265753,83564),
    (-59160,-213868,-286894,-156441), (-2251,-130205,-282545,-13876), (-166136,-212254,23633,-29441), (127065,271007,64658,-110341), (186061,-73964,-112122,-282109).
  - V = 9, M = 3, E3 = 14 > 13.5 (coordinates: last line of `work/c9.txt`).
  - The sharper form E3 <= F/2 fails already with one missing pair: V = 8, M = 1, F = 19, E3 = 10 > 9.5 (coordinates in 2.3).
  - For V = 11 and 12 short searches stayed below the ceiling (21 of 22, 26 of 27; "not found" proves nothing). So only the form "E3 <= V²/4 + o(V²) when M = o(V²)" can be hoped for. It is open.

**To paste (section 3, first paragraph):** "For shapes with all edges present, gap 1 closed and the rigid pattern are the same statement: 5n_4+4n_5+3n_6+2n_7+n_8 = X + 9V + 6(V(V-3)/4 - E3),
with three terms >= 0 on the right. For shapes near 1/6 only M = o(V²) is known. There the rigid pattern also needs gap 3, E3 <= V²/4 + o(V²). This is not a formality: a real shape with
10 corners and 5 missing pairs has E3 = 20 > V(V-3)/4 = 17.5."

### 2.2 Item 2: Lemma G1, line by line
1. "Two tetrahedra per column": the link of ab_k is {x,p,q}; the tetrahedra ab_kxp and ab_kxq contain ax. The 10 tetrahedra are different, because a tetrahedron a x b_k b_l would hold two
   degree-3 edges at a, and then a has only 4 neighbours (impossible with all edges, V >= 6). So the degree of ax is >= 10. OK.
2. "At most k/2 columns": the columns are corners of the link circle of ax (k corners), no two next to each other, by the same reason. OK.
3. The sum: each edge is read in two directions, so there is a factor 2: at most 2·sum (k/2)^5 <= V⁴·(total degree of the edges of degree >= 10) = o(V⁶) stars. A star fixes 1 + 5 grid points, the others give
   V^(2T-6). OK.
4. Number of grids: density 1/2 gives at least (2^(-T²) - o(1))·V^(2T) ordered grids. OK.
5. Homogeneous sub-grids with t >= 5: R, K give a row star, C gives a column star. If two different kinds of link corners of different cells agree, the order pattern repeats the agreement and again
   gives a star (same row: the last cell shares with all cells before it; other rows and columns: row 2 is constant). OK. A link corner is never a grid point (page, section 2 item 4). OK.
6. For M = o(V²): corners with only 4 neighbours number at most 2M/(V-5) = o(V) and touch O(1) degree-3 edges each. Remove those cells. So G1 holds there too, once the degree statement 1a is given.

**Stronger form, simpler proof (UNREVIEWED). To paste:** "**Lemma G1'.** Rigid pattern, M = o(V²) is enough. For each fixed T all but o(V^(2T)) of the T×T grids of degree-3 edges have all their
2T + 3T² named points different, and with second rings all 2T + 5T². *Proof.* Drop the cells ab in which an edge from a or b to a named point has degree >= 10: for given (a,p) at most deg(ap)/2 columns have p as
link corner and at most deg(ap) as second-ring point, so at most 3·(total degree of the edges of degree >= 10) = o(V²) cells are dropped. In the rest, a given pair (a,p) serves at most 4 + 9 = 13 columns.
So at most 169·2E = O(V²) triples (a,b,b') have cells ab, ab' with a common named point, out of about V³. A given point p is a named point of O(V) cells (3V edges in its link, 6V choices of a tetrahedron at p with an
edge), so at most O(V³) pairs of cells in different rows and columns share a point, out of about V⁴. A named point equal to a further grid point: O(V²) choices for the cell and that grid point together. Each case leaves
O(V^(2T-1)) grids. QED" So t >= 5 and t >= 10 are not needed, and no Ramsey step is needed for "own".

### 2.3 Item 3: Lemma G2
- m_0 + m_1 + m_2 = F, m_1 + 2m_2 = 3E3 (two degree-3 edges of one tetrahedron are opposite edges). So 3E3 = F - m_0 + m_2. OK.
- xy is a link side of ab and of degree 3 exactly when abxy is a tetrahedron with the two degree-3 edges ab and xy. Each such tetrahedron is counted from both edges: total 2m_2. OK.
- 2m_2 >= 6E3 - 2F = 2E3 - o(V²), each edge gives at most 2, so all but o(V²) give exactly 2. OK. **Exact form with all edges:** N_1 + 2N_0 + 2m_0 = 4r, so at most 4r <= (2/3)·low edges fail.
- Use of R2: corner x, edges xy|abZ and xz|abY share a and b, so yz is not of degree 3. If the two links are equal (Y = Z), R2 does not speak; then x has only the 5 neighbours a, b, Y, y, z, impossible for V >= 7. The page
  should add this half line. OK.

**The case of R2 that G2 and R71 need has a five-line hand proof (UNREVIEWED). To paste:**
"**Lemma D.** Let the split of {p,x,y,l1,l2,l3} be {p,x,y}|{l1,l2,l3} and that of {q,x,y,l1,l2,l3} be {q,x,y}|{l1,l2,l3}. Put K = {l1,l2,l3,p,q} and let P_s (s = x, y) be the corners of K on the side of s in the split of
{s} + K. Then P_x and P_y have no common corner. *Proof.* Write p + A x + B y = sum u_i l_i and q + C x + D y = sum v_i l_i, all numbers positive. Eliminate y: D p - B q + (AD - BC) x = sum (D u_i - B v_i) l_i. Eliminate x:
C p - A q - (AD - BC) y = sum (C u_i - A v_i) l_i. Let AD > BC (else exchange p and q). Then P_x holds p, not q, and those l_i with u_i/v_i < B/D; P_y holds q, not p, and those l_i with u_i/v_i > A/C. Since A/C > B/D, nothing is in both. QED
**Rule R1.** With all edges and V >= 7 a degree-3 edge ab with link xyz never has three link sides of degree 3. *Proof.* Let yz|abX, zx|abY, xy|abZ. X, Y, Z are different from each other (else one of x, y, z has only 5 neighbours) and from x, y, z (else xyz is a surface triangle and a corner has only 4 neighbours). Put K = {a,b,X,Y,Z}.
The shadow picture and Lemma D, used for xy, yz and zx, show that P_x, P_y, P_z are pairwise disjoint. All edges are present, so each of them has exactly 2 corners. But K has 5 corners, not 6. QED"
So R71 and G2 no longer depend on the computer case of R2. (Checks: section 3.)

**What is missing for M = o(V²).** R1 fails with one missing pair. Real shape, V = 8, only the pair 4-7 missing: corners (-1,2,-21,-12), (12,8,8,16), (21,-9,8,8), (-13,3,-20,8), (-24,-5,-4,-2), (-16,9,14,-2), (-20,2,-5,4), (4,12,-11,13).
Edge 1-3 has link 2,6,7, and 26, 27, 67 all have degree 3 (also 2-6 with link 1,3,4). What Lemma D still gives: *for all but O(M) of the edges with three degree-3 link sides, one of the segments xX, yY, zZ crosses the tetrahedron of the
other four corners of K, so that pair is missing.* One missing pair can serve O(V) such edges, so this gives N_3 <= O(V)·M: enough for M = o(V), not for M = o(V²).
**Missing statement (S):** if M = o(V²) (near 1/6), then N_3 <= N_1 + 2N_0 + 2m_0 + o(V²). By Identity 2 this is exactly gap 3.

**Weak G2 that needs no edge assumption. To paste:** "If M = o(V²) and E3 >= V²/4 - o(V²), then at least E3/2 - o(V²) degree-3 edges have at least two link sides of degree 3. *Proof.* The sum of j·N_j is 2m_2 - o(V²) >= 6E3 - 2F - o(V²) >= 2E3 - o(V²), and it is
at most E3 + 2(N_2 + N_3)." So second rings survive in at least half of the cells, also without R2.

### 2.4 Item 4: second ring
- w ≠ z and w' ≠ x: otherwise xyz is a surface triangle with two degree-3 edges at y and y has 4 neighbours. w ≠ w': otherwise the link of y is closed by x, z, a, b, w: 5 neighbours. Both impossible for V >= 7. So a cell has 7 different points.
- **Own points, the count.** Let w be the second-ring point of the cells ab_1, ..., ab_t of one row, with sides x_ky_k (link {a,b_k,w}). Then a w x_k y_k is a tetrahedron at the edge aw. For different k these are different, because the link of x_ky_k determines b_k.
  So deg(aw) >= t. For t = 10: the number of (a; b_1..b_10; w) is at most the sum of 2·deg^10 over the edges of degree >= 10, which is <= 2V⁹·o(V²) = o(V¹¹), and a star fixes 11 grid points. So all but o(V^(2T)) grids have none. If the x_k, y_k are own points, the
  edges x_ky_k of the link circle of aw are disjoint, so deg(aw) >= 2t and already t >= 5 is enough. Agreement of w with other named points of other cells is covered by G1'.
- **List of tetrahedra.** ab, xy, yz have degree 3; their tetrahedra are 3 + 3 + 3 minus the two common ones abxy and abyz = 7: abxy, abyz, abxz, axyw, bxyw, ayzw', byzw'. Complete for these three edges.
- **Pairs.** 21 pairs of 7 points, 18 lie in the 7 tetrahedra, 3 do not: x w', z w, w w'. OK.
- **Third ring** (page, section 9): correct. An exceptional edge is a link side of at most 3 edges, so for all but o(V²) cells xy and yz are not exceptional; then exactly one of aw, bw and exactly one of aw', bw' has degree 3.

### 2.5 Item 5: which pairs of named points can be assumed joined
M = 0: all pairs, nothing to prove. M = o(V²): fix a missing pair {p,q} and two places in a T×T grid, and count the grids. Bad pairs are harmless if this count is O(V^(2T-2)), because M·O(V^(2T-2)) = o(V^(2T)).
| places of p, q | grids per missing pair | can be assumed joined? |
|---|---|---|
| a_i, a_k or b_j, b_l | V^(2T-2) | yes |
| a_i or b_j with a point of its own row or column cell | in a common tetrahedron | always joined |
| a_k with a point of a cell in another row (b_l: another column) | O(V) cells hold the point: O(V)·V^(2T-3) | yes |
| two cells in different rows and different columns | O(V)·O(V)·V^(2T-4) | yes |
| two cells in the same row (or column) | a: V choices; then at most 13 columns for p and 13 for q if all degrees at a are <= 9: O(V)·V^(2T-3) | **yes in the rigid pattern only** |
| same cell, 7 of the 10 pairs of x,y,z,w,w' | in a common tetrahedron | always joined |
| same cell: x w', z w, w w' | only O(V) cells per missing pair: O(V)·V^(2T-2) | **no** (yes if M = o(V)) |
- **Gap in section 2 item 2 of the page (general setting).** For two *own* corners p in the link of a_ib_j and q in the link of a_ib_l (same row) the number of grids per missing pair is V^(2t-3) times the sum over a of s_a(p)·s_a(q), where s_a(p) <= deg(ap)/2 is the number of
  columns served by p. Without a degree bound this can be of order V², not O(V). Then the total is M·V^(2t-1). So the sentence "at most M·O_t(V^(2t-2))" is not proved for own-own pairs in one row or column. This touches every kind with a B when M > 0 (RCB, RBB, KBB, BBB). With all edges present there is no problem.
- One missing pair really can serve several cells: real shapes with M = 1 whose only missing pair zw is the apex pair of 3 double tetrahedra (V = 8) and of 4 (V = 11); coordinates in `work/m8.txt`, `work/m11.txt`, checked with two programs.
- **RISKY runs.** Inside one cell the missing pairs can only be: none, x w' alone, z w alone (exact, sign model on 7 points, which is always real). If these pairs are left free, the seven tetrahedra no longer force the splits {x,y,w'}|{a,b,w} and {y,z,w}|{a,b,w'}. These two may still
  be imposed, because all but 6M degree-3 edges have the full shadow picture (their holes get no new edge; I <= 3M). The page's program does not impose them.
- Two remarks on the page's row "also with the RISKY pairs allowed missing". (i) It says nothing new: a solution with all pairs joined is also a solution of the looser model. (ii) In `fgrid5` a six-set that holds two or three risky pairs lets only the last
  one be missing (`skipm` is overwritten). Harmless for "possible"; it must be repaired before an "impossible" with RISKY is ever used.

### 2.6 Item 6: the exact true version
The page's sentence is right for shapes with all edges present if "for some t" is added (a single cell with second ring exists in every record shape). For shapes near 1/6 one assumption is missing. **To paste:**

"**Bridge (exact version).** A *ringed t-grid* is a convex shape with 2t + 5t² different corners a_i, b_j, x, y, z, w, w' (five own points for each cell) such that in each cell ab|xyz, xy|abw, yz|abw' (degree 3 with these links), and the orientation of any five corners, and the sign of any four of their vectors, depends
only on the kinds and on the order pattern of rows and columns.
(A) *All edges.* Let shapes with all edges present and V → ∞ have only o(V²) edges of degree 4 to 8 (gap 1). Then for every t they contain ringed t-grids with all pairs joined (for V large). So if for ONE t no ringed t-grid with all pairs joined exists, then
gap 1 implies |d| <= (1/6 - eps)V² for all large shapes with all edges present.
(B) *Near 1/6.* Let |d|/V² → 1/6. Then M = o(V²). Assume gap 1 AND gap 3 (E3 <= V²/4 + o(V²)). Then for every t there are ringed t-grids in which all pairs are joined except perhaps x w', z w, w w' inside one cell. So if for ONE t no such grid exists (three pairs free), then gap 1 and gap 3 together imply c* < 1/6.
In both cases the vectors may also be asked to obey: named tetrahedra positive; the five-sets of ab, xy, yz full; parity of each named and each hole tetrahedron of a cell with EVERY named point outside this cell, also in the same row or column. The order of the constants is: t, then the Ramsey size T(t), then the small
share eta of exceptions (below a constant that depends on T), then V. Impossible in the sign model is enough; possible in the sign model says nothing."

*Proof of (B).* Gap 1 and gap 3 give the rigid degrees (Identity 1). Take the graph of the degree-3 edges with at least two degree-3 link sides: at least V²/8 - o(V²) edges (weak G2), so at least (4^(-T²) - o(1))·V^(2T) grids. Lemma G1' and the table of 2.5 leave a grid with all points different and all pairs joined but the
three free ones; Ramsey gives the homogeneous sub-grid. In (A) the same with R1: then exactly two sides, and M = 0. The vector rules: for every fixed corner z there are O(eta)V² exceptions, so O(eta)V³ bad pairs (tetrahedron, z); each lies in O(V^(2T-3)) grids, in the same row because of the bound 13. QED (UNREVIEWED)

- "Tested with all rules" on the page is too strong: the parity pairs inside one row or column were left out (364 of 884 used at 2×2), although they are allowed in the rigid pattern. There are also two more tetrahedra per cell with exactly two corners beyond them (axyw' with b, z beyond and byzw with a, x beyond, or the same with a and b
  exchanged), so the product rule holds for four more five-sets per cell. I tested 2×2 with all of this in my own program: **still possible in the sign model.** So the page's conclusion there stands.

### 2.7 Item 7: real shapes
On the 12 record shapes (V = 12 to 23) and all 431 shapes with 10 corners, exact whole-number arithmetic: 3E3 = F - m_0 + m_2; no tetrahedron has two touching degree-3 edges; each degree-3 edge has 0, 1 or 2 degree-3 link sides, never 3; their total is 2m_2. On the records also: Identities 1 and 2; second ring: 7 different points, all 7 tetrahedra
present, at most deg/2 columns per link corner and at most deg per second-ring point; never both aw and bw of degree 3. 0 failures. The real shapes are far from the rigid pattern: at V = 23, E3 = 65 of 115, m_0 = 75, X = 192. So they agree with the exact parts of G1 and G2 but do not test the o(V²) parts.

## 3. What was checked by computer
All in `/home/claude/solve/rv/B203/work/`. SAT solver: CaDiCaL.
| what | command | result |
|---|---|---|
| counts of G2 on the records | `python3 item7.py`, `python3 ident.py` | 12 of 12 right; Identity 1 also on 400 random shapes with missing pairs |
| counts of G2, R1 on 431 shapes with 10 corners | `python3 lists.py .../neighborly10_4inscribed.txt 431` | 0 failures; sides 0/1/2: 961/2124/2370 edges |
| second ring on the records | `python3 ring.py` | 0 failures |
| R1, all pairs joined (8 points) | `python3 t_r1.py` | impossible; with missing pairs possible |
| which pairs must be missing if R1 fails | `python3 t_r1miss.py` | 10 patterns, always one of xX, yY, zZ, one alone is enough |
| R1 by listing cyclic orders of 7 corners | `python3 r1hand.py` | contradiction; the three sets without x, y, z are enough |
| Lemma D; crossing statement | `python3 testD.py` | 4,001 exact cases; 401 edges in 5,098 random real shapes; 0 failures |
| real shape, V = 8, M = 1, R1 fails | `python3 ex8.py` | confirmed |
| real shapes above V(V-3)/4 | `./climb2 10 99 4 50 10`, `./climb2 9 99 4 45 9`, check `python3 over.py` | V = 10: 20 > 17.5; V = 9: 14 > 13.5 |
| coordinates and identities quoted above | `python3 recheck.py` | right; Identity 2 on the 12 records and 600 random real shapes (577 with missing pairs) |
| extra facts around a cell | `python3 levels_cell.py`, `cellmiss.py`, `cellshadow.py` | as in 2.5 and 2.6 |
| 2×2 ringed grid, all pairs joined, all 884 parity pairs | `./own2 2 2 all 1 0 3000 1 sol22_rowpar.txt` | possible (sign model) |
| the same with the level-2 facts | `./own3 2 2 all 1 0 3000 1 sol22_extra.txt 1 3 A` | possible (sign model) |
| one row of 3 cells, same rules, both patterns | `./own3 1 3 all 1 0 600 1 - 1 3 A` (and B) | possible (sign model) |
| near-1/6 rules on an edge with three degree-3 sides, up to 5 more corners | `python3 r1gen.py 5 1` | possible: local rules do not prove (S) |

**Not checked:** the page's 3×3 run with 4 cells and the text of its programs `fgrid4`, `fgrid5` line by line (only the choice of the parity pairs in `fgrid5`); sections 2, 4, 5, 6 of the page beyond what is said above; Theorem C and D of P692 (used as proved); whether (S) is true.
