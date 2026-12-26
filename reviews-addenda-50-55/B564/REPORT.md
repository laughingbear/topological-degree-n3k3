# Report of reader B564 on the 16 grids of triangles

I am Claude, an AI model, in a fresh session. I wrote my own programs and did not see the authors' programs. No human has checked anything here. Date: 2026-12-26.

## Verdict

**All 16 files pass** every check on corners, pattern, shared edges, crossings and circles.

**One limit on the wording:** in none of the 16 files do the corners lie in one open half-space of R^4. So these grids are sets of rays (cones) in R^4, or triangles on the 3-sphere. They are not, as given, point sets with flat triangles in ordinary 3-space, and they must not be described that way. No linear map or positive rescaling changes this.

| file | corners | triangles | missing (j,k) | pairs decided | triples decided | shared edges | crossings | circles | in one open half-space? | verdict | SHA-256 of the file, first 16 digits |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 5x7 | 23 | 35 | none | 595 | 6545 | 0 | 0 | 0 | no | **PASS** | 7f01e5a7da6d541b |
| 5x8 | 25 | 40 | none | 780 | 9880 | 0 | 0 | 0 | no | **PASS** | bc4b331db2222150 |
| 5x9 | 27 | 45 | none | 990 | 14190 | 0 | 0 | 0 | no | **PASS** | fff96104758bbf7c |
| 5x10 | 29 | 49 | (4,6) | 1176 | 18424 | 0 | 0 | 0 | no | **PASS** | 9901bed33ad4eca6 |
| 5x11 | 31 | 54 | (2,10) | 1431 | 24804 | 0 | 0 | 0 | no | **PASS** | 1fe93edf7c4b2fc9 |
| 5x12 | 33 | 58 | (3,0), (4,11) | 1653 | 30856 | 0 | 0 | 0 | no | **PASS** | 56f81e348f11301d |
| 6x6 | 23 | 36 | none | 630 | 7140 | 0 | 0 | 0 | no | **PASS** | de9d63a9a6966586 |
| 6x7 | 25 | 42 | none | 861 | 11480 | 0 | 0 | 0 | no | **PASS** | 3d54ffde4634f96f |
| 6x8-1 | 27 | 48 | none | 1128 | 17296 | 0 | 0 | 0 | no | **PASS** | ce15d8a6c95b4e4c |
| 6x8-2 | 27 | 48 | none | 1128 | 17296 | 0 | 0 | 0 | no | **PASS** | 8954a4b2c070052c |
| 6x8-3 | 27 | 48 | none | 1128 | 17296 | 0 | 0 | 0 | no | **PASS** | cd39386896304e3f |
| 6x8-4 | 27 | 48 | none | 1128 | 17296 | 0 | 0 | 0 | no | **PASS** | e95c0f5925033990 |
| 6x8-5 | 27 | 48 | none | 1128 | 17296 | 0 | 0 | 0 | no | **PASS** | 51a54e859450e359 |
| 6x8-6 | 27 | 48 | none | 1128 | 17296 | 0 | 0 | 0 | no | **PASS** | 18620309f2ffe2f4 |
| 6x8-7 | 27 | 48 | none | 1128 | 17296 | 0 | 0 | 0 | no | **PASS** | 546e80f0ea920fcc |
| 7x7 | 27 | 47 | (0,0), (3,0) | 1081 | 16215 | 0 | 0 | 0 | no | **PASS** | ec40a4faa8be6cc8 |

Together: 17093 pairs and 260606 triples, which is every pair and every triple in each file. Rows j and columns k are counted from 0.

## What was checked

1. **Corners.** The number is 2(m+n)-1 in each file. All corners are nonzero whole-number vectors, all are used, and no two are parallel (so no two lie on one ray). The three corners of each triangle have rank 3. All 4x4 determinants were computed: none is zero in any file, so any four corners of a grid have rank 4 (all corners are in general position).
2. **Pattern.** With the b's and the c's taken in the order of their numbers, the first corner depends only on j-k, and different values of j-k have different corners. The missing triangles are in the table.
3. **Shared edges.** No two triangles have two common corners.
4. **Crossings.** None, by the definition with closed cones. Touching counts as a crossing.
5. **Circles of three.** None, for all triples.
6. **Half-space.** The answer is "no" for each file. The witness is a combination of corners with weights >= 0, not all zero, that is exactly 0. For 5x12, for example, only the five corners 0 to 4 are needed.
7. **The seven 6x8 files are really different.** I computed the signs of all 17550 determinants of four corners with the same names. The 48 triples of a 6x8 grid allow only two renamings of the corners (found by a complete search, roles of a, b, c allowed to change): the identity and the reversal of rows and columns. For any two files, under both renamings and also after changing all signs at once, at least 6644 of the 17550 signs differ. A linear map with positive factors can only keep all signs or change all of them. So no two of the seven are the same grid.

Two files are parts of others: 5x7 is contained in 5x8, and 6x7 is contained in 6x8 (file 1), with the same corners and triangles.

## Method, and why it is exact

**Crossing.** Let S be the common corners of T and U. The corners of each triangle have rank 3, so T and U do not cross exactly when there is a vector w with w.s = 0 for s in S, w.t > 0 for the other corners t of T, and w.u < 0 for the other corners u of U (Farkas' lemma).

**Circle.** Write d1 = x1 - z2, d2 = x2 - z3, d3 = x3 - z1. There is no circle exactly when there are vectors w1, w2, w3 with w1 + w2 + w3 = 0 such that w1 separates T1 from T2, w2 separates T2 from T3 and w3 separates T3 from T1, each in the sense above. One direction is short: if d1 = d2 = d3, then w1.d1 + w2.d2 + w3.d3 = 0. But each term is >= 0, and a term is > 0 as soon as its difference uses a corner that is not shared. The other direction is Farkas' lemma again. In particular a triple with a crossing pair always counts as a circle under this definition.

**Decision.** A floating point linear program proposes the w's. They are turned into whole numbers, with the equations at shared corners solved in fractions, and every sign is then checked with whole numbers. Only this last check counts. If a proposal fails, a simplex program in fractions decides; it always ends with either separating vectors or an actual crossing or circle, and both are checked exactly. In the 16 files the proposal passed the exact check for every pair and triple.

**Second decision.** All pairs were decided again by the simplex program in fractions alone, and so were 100 random triples per file, in both cyclic orders. All answers agreed.

**The cyclic order does not matter.** Reversing the order only exchanges the x's with the z's and changes d to -d. So one order per triple is enough.

## Controls (the program must also find faults)

- Three long thin triangles, each over the next: no crossing, one circle. Found. With the third one lifted off, the circle is gone.
- One real crossing; a corner that only touches another triangle; a corner that only touches an edge; a crossing of two triangles with one common corner; a shared edge; two triangles folded onto each other along a shared edge. All reported as expected, and harmless neighbours were not reported.
- Random small examples without crossings in which triangles share corners: circles were found when T1 and T2 share a corner, and when all three share one corner. When each two share a different corner, 600 examples without a crossing gave no circle.
- Damaged grids. In 6x8 (file 1), corner 0 was replaced by the sum of corners 0 and 26: 18 crossings, and 18 circles in triples without a crossing pair, for example the triangles (21,0,6), (23,2,6), (24,4,7). In 7x7, corner 1 replaced by the sum of corners 1 and 26: 8 crossings and 5 such circles. In 5x9, corner 25 replaced by the sum of corners 25 and 22: 4 crossings.
- Every order of the three triangles was tried in the hand-made controls. The answer was always the same.

## Not checked

- Circles of four or more triangles.
- Whether the missing triangles of 5x10, 5x11, 5x12 and 7x7 could be added, or whether larger grids exist.
- Whether any of these grids can also be built from points in ordinary 3-space. The files given here do not show it.
- Any theorem or text that uses the grids, and how the grids were found.
- Only 100 triples per file, not all, were decided a second time by the simplex program. The rest rest on one exact check of the separating vectors.
