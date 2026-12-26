# REPORT B221: complete chain of P706, read from the beginning
All pairs joined. Everything in this file is by one reader (Claude); no human has checked it.

## 1. Result
I could not break the chain. One real leak was found (rule (iv) against P2'); it touches 3 of 137 patterns and is gone in B220's table `final2`.
**Recommended basis: final2** = the list of 137 without 61, 106, 107: 134 patterns, rule (iv) and the corner g not used, l = (0, 5/2, 19/10, 8/5, -10, 16/5), F >= 1/10 for all degrees, D = 20.
> For every convex shape in 4-space with tetrahedral surface, V >= 6 corners, all pairs joined, and every vertex map: |d| <= (1/6 - eta0) V^2 with **eta0 = 6.3*10^-14** (4.2*10^-14 without R71). It rests on the computer part (step 7) as given.

| step | verdict | reason |
|---|---|---|
| 1 | CORRECT | derived again. For all pairs joined: 7V + (5/2)q + 3D + sum def = 12 eta V^2, q <= 4.8 eta V^2, D <= 4 eta V^2; unwanted pairs <= sum def + even <= 32 eta V^2 (36 is safe). d < 0: reflect the vectors. General position: move points and vectors a little |
| 2 | CORRECT | 6144*2^L again: sum of even_s/s <= 8 eta V^2, some s in [V/4, V/2] has even_s < 12 eta V^2, chance >= 4^-5 * 2^-(L-1). For V >= 10^6 the slack 8/ln 2 = 11.55 < 12 absorbs the lower-order factor |
| 3 | CORRECT | fan, no inner corner, kinds, hidden face, mark = ear with hidden face in the surface |
| 4 | CORRECT | E1 to E4 exact, R5 and R6 derived again, bounds 120 and 480 right |
| 5 | CORRECT | (a) to (e) derived again; two facts used by the programs were not proved anywhere: proof in 3.1 |
| 6 | CORRECT for final2; CORRECT WITH REPAIR for the 137 list | Lemma L' right; the repair is P2' also for rule (iv), section 2 |
| 7 | conditions P1' to P3 and matching checked (section 2); fixed point NOT recomputed by me | |
| 8 | CORRECT, constants simplified | section 3.3; R71 is not needed |

## 2. Priority task: the 137 patterns
**(a) Conditions.** Checked on every sign clause of B220's `sat.py`, not on its comments (`work/pcond.py`), with the file as of 13:28.
P1' and P2' hold in every clause of every pattern, also for learned facts: a learned fact only says "nobody else beyond T", and each clause that then uses it obeys P1', P2'.
Every part is connected, all named corners are corners of the part, all objects lie on its border, every told ring side has its own fan triangle.
**The leak.** In the version of 11:56, rule (iv) was also written for T = p q c c' with nobody beyond and no own fan triangle at cc'. Then T+B has two ring corners only, and one bad pair (T,g) could serve unboundedly many disjoint occurrences: Lemma L' fails.
Only patterns 61, 106, 107 use rule (iv). B220 repaired the file at 13:28; B220 and B222 report the three still impossible. I did not rerun them. final2 does not use them.
P3 (by reading): g occurs only as "an unnamed corner, not beyond T"; my script's P3 counter was wrongly set up and is not used here.
**(b) Occurrence.** Own generator and own matcher (`work/geo.py, occ.py, occ2.py`): copies of the part, copies with turned or mirrored gluings, copies with one object spoiled; then grown up to degree 15, turned, mirrored, ends exchanged. Abstract stars, each pattern tested alone.
To measure the power I also wrote a wrong matcher that makes the error of the 109 version.
Totals: 7,979 stars that hold the pattern, 21,662 that do not, 5,349 of these fool the wrong matcher.
- B220 (`starfix eval`, one-tetrahedron table switched off): **0 differences**.
- A2 v5 (`contains`): **never reports a pattern that is not there**. It misses 1,894 occurrences, all in stars with a tetrahedron type that its one-tetrahedron table forbids anyway. Harmless: a miss can only weaken an exclusion.
- Not met: patterns 73, 126 (my generator made no clean star with them). For patterns with 0 in the column "fooling" the turned-gluing error could not be provoked.
- The matching was tested through `eval`; the fixed-point run uses the same tables (`matches`, `combine`), read, not tested apart.
**Real shapes** are section 4.

| no. | tetrahedra | corners | P1' | P2' | parity (P3) | connected, corners, objects | stars holding it | stars without it | of these fooling the wrong matcher | B220 wrong | A2 found where absent | A2 missed (allowed types) |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 0 | 2 | 5 | ok | ok | none | ok | 156 | 24 | 0 | 0 | 0 | 0 |
| 1 | 2 | 5 | ok | ok | none | ok | 151 | 29 | 0 | 0 | 0 | 0 |
| 2 | 2 | 5 | ok | ok | none | ok | 30 | 170 | 22 | 0 | 0 | 0 |
| 3 | 2 | 5 | ok | ok | none | ok | 123 | 57 | 0 | 0 | 0 | 0 |
| 4 | 2 | 5 | ok | ok | none | ok | 25 | 168 | 14 | 0 | 0 | 0 |
| 5 | 2 | 5 | ok | ok | none | ok | 125 | 70 | 16 | 0 | 0 | 0 |
| 6 | 2 | 5 | ok | ok | none | ok | 57 | 163 | 0 | 0 | 0 | 0 |
| 7 | 2 | 5 | ok | ok | none | ok | 24 | 156 | 0 | 0 | 0 | 0 |
| 8 | 3 | 6 | ok | ok | none | ok | 103 | 77 | 0 | 0 | 0 | 0 |
| 9 | 3 | 6 | ok | ok | none | ok | 138 | 42 | 0 | 0 | 0 | 0 |
| 10 | 3 | 6 | ok | ok | none | ok | 38 | 195 | 64 | 0 | 0 | 0 |
| 11 | 3 | 6 | ok | ok | none | ok | 114 | 126 | 75 | 0 | 0 | 0 |
| 12 | 3 | 6 | ok | ok | none | ok | 42 | 191 | 62 | 0 | 0 | 0 |
| 13 | 3 | 6 | ok | ok | none | ok | 55 | 125 | 0 | 0 | 0 | 0 |
| 14 | 3 | 6 | ok | ok | none | ok | 101 | 79 | 0 | 0 | 0 | 0 |
| 15 | 3 | 6 | ok | ok | none | ok | 25 | 167 | 14 | 0 | 0 | 0 |
| 16 | 3 | 6 | ok | ok | none | ok | 101 | 79 | 0 | 0 | 0 | 0 |
| 17 | 3 | 6 | ok | ok | none | ok | 121 | 119 | 71 | 0 | 0 | 0 |
| 18 | 3 | 6 | ok | ok | none | ok | 119 | 61 | 0 | 0 | 0 | 0 |
| 19 | 3 | 6 | ok | ok | none | ok | 43 | 177 | 3 | 0 | 0 | 0 |
| 20 | 3 | 6 | ok | ok | none | ok | 95 | 145 | 78 | 0 | 0 | 0 |
| 21 | 3 | 6 | ok | ok | none | ok | 43 | 177 | 0 | 0 | 0 | 0 |
| 22 | 3 | 6 | ok | ok | none | ok | 41 | 196 | 20 | 0 | 0 | 0 |
| 23 | 3 | 6 | ok | ok | none | ok | 103 | 77 | 0 | 0 | 0 | 0 |
| 24 | 3 | 6 | ok | ok | none | ok | 110 | 130 | 81 | 0 | 0 | 0 |
| 25 | 3 | 6 | ok | ok | none | ok | 43 | 177 | 0 | 0 | 0 | 0 |
| 26 | 3 | 6 | ok | ok | none | ok | 42 | 179 | 2 | 0 | 0 | 0 |
| 27 | 3 | 6 | ok | ok | none | ok | 51 | 178 | 13 | 0 | 0 | 0 |
| 28 | 3 | 6 | ok | ok | none | ok | 46 | 187 | 14 | 0 | 0 | 0 |
| 29 | 3 | 6 | ok | ok | none | ok | 40 | 180 | 0 | 0 | 0 | 0 |
| 30 | 3 | 6 | ok | ok | none | ok | 40 | 190 | 15 | 0 | 0 | 0 |
| 31 | 3 | 6 | ok | ok | none | ok | 44 | 176 | 0 | 0 | 0 | 0 |
| 32 | 3 | 6 | ok | ok | none | ok | 74 | 166 | 117 | 0 | 0 | 0 |
| 33 | 3 | 6 | ok | ok | none | ok | 29 | 147 | 9 | 0 | 0 | 0 |
| 34 | 3 | 6 | ok | ok | none | ok | 29 | 211 | 100 | 0 | 0 | 0 |
| 35 | 3 | 6 | ok | ok | none | ok | 44 | 182 | 21 | 0 | 0 | 0 |
| 36 | 3 | 6 | ok | ok | none | ok | 41 | 179 | 0 | 0 | 0 | 0 |
| 37 | 3 | 6 | ok | ok | none | ok | 36 | 156 | 13 | 0 | 0 | 0 |
| 38 | 3 | 6 | ok | ok | none | ok | 100 | 140 | 99 | 0 | 0 | 0 |
| 39 | 4 | 7 | ok | ok | none | ok | 59 | 194 | 36 | 0 | 0 | 0 |
| 40 | 4 | 7 | ok | ok | none | ok | 20 | 182 | 25 | 0 | 0 | 0 |
| 41 | 4 | 7 | ok | ok | none | ok | 107 | 133 | 99 | 0 | 0 | 0 |
| 42 | 4 | 7 | ok | ok | none | ok | 110 | 130 | 98 | 0 | 0 | 0 |
| 43 | 4 | 7 | ok | ok | none | ok | 97 | 143 | 72 | 0 | 0 | 0 |
| 44 | 4 | 7 | ok | ok | none | ok | 52 | 168 | 0 | 0 | 0 | 0 |
| 45 | 4 | 7 | ok | ok | none | ok | 91 | 101 | 21 | 0 | 0 | 0 |
| 46 | 4 | 7 | ok | ok | none | ok | 45 | 175 | 0 | 0 | 0 | 0 |
| 47 | 4 | 7 | ok | ok | none | ok | 47 | 173 | 0 | 0 | 0 | 0 |
| 48 | 4 | 7 | ok | ok | none | ok | 37 | 203 | 92 | 0 | 0 | 0 |
| 49 | 4 | 7 | ok | ok | none | ok | 85 | 155 | 79 | 0 | 0 | 0 |
| 50 | 4 | 7 | ok | ok | none | ok | 111 | 69 | 0 | 0 | 0 | 0 |
| 51 | 4 | 7 | ok | ok | none | ok | 46 | 174 | 0 | 0 | 0 | 0 |
| 52 | 4 | 7 | ok | ok | none | ok | 41 | 185 | 7 | 0 | 0 | 0 |
| 53 | 4 | 7 | ok | ok | none | ok | 112 | 68 | 0 | 0 | 0 | 0 |
| 54 | 4 | 7 | ok | ok | none | ok | 45 | 175 | 0 | 0 | 0 | 0 |
| 55 | 4 | 7 | ok | ok | none | ok | 122 | 118 | 75 | 0 | 0 | 0 |
| 56 | 4 | 7 | ok | ok | none | ok | 30 | 150 | 0 | 0 | 0 | 0 |
| 57 | 4 | 7 | ok | ok | none | ok | 32 | 204 | 89 | 0 | 0 | 0 |
| 58 | 4 | 7 | ok | ok | none | ok | 43 | 193 | 18 | 0 | 0 | 0 |
| 59 | 4 | 7 | ok | ok | none | ok | 46 | 188 | 16 | 0 | 0 | 0 |
| 60 | 4 | 7 | ok | ok | none | ok | 113 | 67 | 0 | 0 | 0 | 0 |
| 61 | 4 | 7 | ok | ok | used; P2' broken before the repair of 13:28 | ok | 37 | 194 | 89 | 0 | 0 | 0 |
| 62 | 4 | 7 | ok | ok | none | ok | 49 | 171 | 0 | 0 | 0 | 0 |
| 63 | 4 | 7 | ok | ok | none | ok | 29 | 210 | 76 | 0 | 0 | 0 |
| 64 | 4 | 7 | ok | ok | none | ok | 44 | 185 | 10 | 0 | 0 | 0 |
| 65 | 4 | 7 | ok | ok | none | ok | 59 | 221 | 101 | 0 | 0 | 0 |
| 66 | 4 | 7 | ok | ok | none | ok | 65 | 173 | 105 | 0 | 0 | 0 |
| 67 | 4 | 7 | ok | ok | none | ok | 26 | 159 | 26 | 0 | 0 | 0 |
| 68 | 4 | 7 | ok | ok | none | ok | 24 | 161 | 25 | 0 | 0 | 0 |
| 69 | 4 | 7 | ok | ok | none | ok | 26 | 177 | 39 | 0 | 0 | 0 |
| 70 | 4 | 7 | ok | ok | none | ok | 25 | 161 | 7 | 0 | 0 | 0 |
| 71 | 4 | 7 | ok | ok | none | ok | 38 | 202 | 103 | 0 | 0 | 0 |
| 72 | 4 | 7 | ok | ok | none | ok | 57 | 178 | 15 | 0 | 0 | 0 |
| 73 | 4 | 7 | ok | ok | none | ok | 0 | 174 | 19 | 0 | 0 | 0 |
| 74 | 4 | 7 | ok | ok | none | ok | 29 | 169 | 29 | 0 | 0 | 0 |
| 75 | 4 | 7 | ok | ok | none | ok | 55 | 180 | 22 | 0 | 0 | 0 |
| 76 | 4 | 7 | ok | ok | none | ok | 48 | 172 | 0 | 0 | 0 | 0 |
| 77 | 4 | 7 | ok | ok | none | ok | 48 | 153 | 45 | 0 | 0 | 0 |
| 78 | 4 | 7 | ok | ok | none | ok | 37 | 179 | 93 | 0 | 0 | 0 |
| 79 | 4 | 7 | ok | ok | none | ok | 48 | 192 | 21 | 0 | 0 | 0 |
| 80 | 4 | 7 | ok | ok | none | ok | 55 | 135 | 30 | 0 | 0 | 0 |
| 81 | 4 | 7 | ok | ok | none | ok | 53 | 186 | 111 | 0 | 0 | 0 |
| 82 | 4 | 7 | ok | ok | none | ok | 67 | 170 | 101 | 0 | 0 | 0 |
| 83 | 4 | 7 | ok | ok | none | ok | 53 | 169 | 3 | 0 | 0 | 0 |
| 84 | 4 | 7 | ok | ok | none | ok | 15 | 180 | 10 | 0 | 0 | 0 |
| 85 | 4 | 7 | ok | ok | none | ok | 31 | 206 | 119 | 0 | 0 | 0 |
| 86 | 5 | 8 | ok | ok | none | ok | 100 | 140 | 86 | 0 | 0 | 0 |
| 87 | 5 | 8 | ok | ok | none | ok | 26 | 146 | 14 | 0 | 0 | 0 |
| 88 | 5 | 8 | ok | ok | none | ok | 88 | 152 | 93 | 0 | 0 | 0 |
| 89 | 5 | 8 | ok | ok | none | ok | 52 | 187 | 25 | 0 | 0 | 0 |
| 90 | 5 | 8 | ok | ok | none | ok | 66 | 174 | 99 | 0 | 0 | 0 |
| 91 | 5 | 8 | ok | ok | none | ok | 11 | 187 | 62 | 0 | 0 | 0 |
| 92 | 5 | 8 | ok | ok | none | ok | 41 | 233 | 109 | 0 | 0 | 0 |
| 93 | 5 | 8 | ok | ok | none | ok | 29 | 156 | 1 | 0 | 0 | 0 |
| 94 | 5 | 8 | ok | ok | none | ok | 27 | 146 | 10 | 0 | 0 | 0 |
| 95 | 5 | 8 | ok | ok | none | ok | 95 | 95 | 15 | 0 | 0 | 0 |
| 96 | 5 | 8 | ok | ok | none | ok | 33 | 156 | 46 | 0 | 0 | 0 |
| 97 | 6 | 9 | ok | ok | none | ok | 82 | 133 | 52 | 0 | 0 | 0 |
| 98 | 6 | 9 | ok | ok | none | ok | 75 | 165 | 88 | 0 | 0 | 0 |
| 99 | 6 | 9 | ok | ok | none | ok | 38 | 154 | 6 | 0 | 0 | 0 |
| 100 | 6 | 9 | ok | ok | none | ok | 41 | 142 | 8 | 0 | 0 | 0 |
| 101 | 6 | 9 | ok | ok | none | ok | 50 | 167 | 2 | 0 | 0 | 0 |
| 102 | 6 | 9 | ok | ok | none | ok | 59 | 180 | 26 | 0 | 0 | 0 |
| 103 | 6 | 9 | ok | ok | none | ok | 106 | 85 | 21 | 0 | 0 | 0 |
| 104 | 6 | 9 | ok | ok | none | ok | 44 | 176 | 0 | 0 | 0 | 0 |
| 105 | 7 | 10 | ok | ok | none | ok | 81 | 159 | 90 | 0 | 0 | 0 |
| 106 | 7 | 10 | ok | ok | used; P2' broken before the repair of 13:28 | ok | 44 | 204 | 51 | 0 | 0 | 0 |
| 107 | 7 | 10 | ok | ok | used; P2' broken before the repair of 13:28 | ok | 45 | 187 | 26 | 0 | 0 | 0 |
| 108 | 2 | 5 | ok | ok | none | ok | 22 | 178 | 21 | 0 | 0 | 0 |
| 109 | 4 | 7 | ok | ok | none | ok | 3 | 170 | 0 | 0 | 0 | 0 |
| 110 | 4 | 7 | ok | ok | none | ok | 59 | 163 | 49 | 0 | 0 | 0 |
| 111 | 4 | 7 | ok | ok | none | ok | 55 | 168 | 30 | 0 | 0 | 0 |
| 112 | 4 | 7 | ok | ok | none | ok | 51 | 229 | 102 | 0 | 0 | 0 |
| 113 | 4 | 7 | ok | ok | none | ok | 56 | 159 | 48 | 0 | 0 | 0 |
| 114 | 2 | 5 | ok | ok | none | ok | 57 | 163 | 0 | 0 | 0 | 0 |
| 115 | 5 | 8 | ok | ok | none | ok | 45 | 235 | 136 | 0 | 0 | 0 |
| 116 | 5 | 8 | ok | ok | none | ok | 106 | 110 | 46 | 0 | 0 | 0 |
| 117 | 5 | 8 | ok | ok | none | ok | 53 | 227 | 133 | 0 | 0 | 0 |
| 118 | 5 | 8 | ok | ok | none | ok | 92 | 148 | 98 | 0 | 0 | 0 |
| 119 | 5 | 8 | ok | ok | none | ok | 24 | 216 | 118 | 0 | 0 | 0 |
| 120 | 4 | 7 | ok | ok | none | ok | 29 | 160 | 14 | 0 | 0 | 0 |
| 121 | 3 | 6 | ok | ok | none | ok | 27 | 157 | 18 | 0 | 0 | 0 |
| 122 | 5 | 8 | ok | ok | none | ok | 47 | 145 | 19 | 0 | 0 | 0 |
| 123 | 4 | 7 | ok | ok | none | ok | 43 | 182 | 16 | 0 | 0 | 0 |
| 124 | 4 | 7 | ok | ok | none | ok | 23 | 167 | 21 | 0 | 0 | 0 |
| 125 | 4 | 7 | ok | ok | none | ok | 39 | 201 | 134 | 0 | 0 | 0 |
| 126 | 4 | 7 | ok | ok | none | ok | 0 | 179 | 0 | 0 | 0 | 0 |
| 127 | 4 | 7 | ok | ok | none | ok | 97 | 143 | 95 | 0 | 0 | 0 |
| 128 | 4 | 7 | ok | ok | none | ok | 120 | 120 | 74 | 0 | 0 | 0 |
| 129 | 4 | 7 | ok | ok | none | ok | 40 | 171 | 57 | 0 | 0 | 0 |
| 130 | 5 | 8 | ok | ok | none | ok | 41 | 148 | 71 | 0 | 0 | 0 |
| 131 | 5 | 8 | ok | ok | none | ok | 77 | 136 | 54 | 0 | 0 | 0 |
| 132 | 5 | 8 | ok | ok | none | ok | 41 | 158 | 34 | 0 | 0 | 0 |
| 133 | 4 | 7 | ok | ok | none | ok | 43 | 189 | 13 | 0 | 0 | 0 |
| 134 | 3 | 6 | ok | ok | none | ok | 31 | 166 | 32 | 0 | 0 | 0 |
| 135 | 5 | 8 | ok | ok | none | ok | 73 | 158 | 64 | 0 | 0 | 0 |
| 136 | 6 | 9 | ok | ok | none | ok | 101 | 139 | 73 | 0 | 0 | 0 |

## 3. Proofs and texts to paste
### 3.1 One diagonal per inner side; types of a glued triangle
Let cc' be an inner side of a fan. The tetrahedra at cc' form a chain between the two fan triangles on cc', which lie on different arcs. So the third corner changes the arc an odd number of times, and at each change cc' is a diagonal. Each of the k-3 tetrahedra has exactly one diagonal in each fan, and each fan has k-3 inner sides. So each inner side is a diagonal exactly once. QED
Let abc be glued, T = abcd with ac in F_q and bd in F_p. The neighbour U = abc + e has one of ab, bc, ca as diagonal; not ca (just shown). Say ab, so e lies between a and b. If ab were in F_q, then ec would be in F_p; but ec crosses bd, also in F_p. So ab is in F_p: the triangle is a q-face of T and a p-face of U. QED
### 3.2 Ring sides without own fan triangle; carried signs
*Ring side.* If p q c c' is a negative surface tetrahedron, both fan triangles on cc' have a negative border side and are unclean, so both ends of the chain at cc' lie in Z. In any part left over, every tetrahedron at cc' has both its faces at cc' glued or open.
Relabel cc' in this whole part as an inner side, negative towards the inside. The table depends only on the signs, which are now the real ones. Weights do not change. A pattern asks for a ring side only together with an own fan triangle, so none can appear. The open run allows every state at an open end. So H2' covers the part. **The argument of B220 is complete.**
*Carried signs.* The signs of p+t and q+t on a glued triangle t are signs of real determinants, the same from both sides; nothing is assumed about them. If the real signs of one tetrahedron T of W are not in the table, one of the facts on p, q and T (two corners beyond at most) is bad. Count this as a pattern with one tetrahedron (P1' holds, no rule (iv)) in the same disjoint family. So a bad fact behind a carried sign is charged once, at the tetrahedron where the table fails.
### 3.3 Step 8 with numbers (final2)
Named ring corners <= 9, so L0 <= 7; s0 = 6. **A1 = 12288*(4+7)*(5*7+7)*2^7 = 726,663,168.** Sum |Z| <= (6 A1 + 221) eta V^2.
*One star.* Each of the four faces of a tetrahedron of Z is a fan triangle (weight >= -21/10) or glued (an open end, cost 20). A part with o open ends has weight >= 10.1 - 20 o. So **F >= -10 - 80|Z|**, hence F - 1/10 >= -90.1 |Z| for Z not empty.
*Upper side.* sum F = -10 R5 + (16/5) R6 = -16.4V - 5.6q + sum'(1.4z - 6.4[j=2] - 7.8[j=3] - 9.2[j=4]) <= 5.6*(36 eta V^2 + 4q) - 5.6q <= 283 eta V^2. No positive term in V.
*Together.* N/10 <= [283 + 90.1 (6 A1 + 221)] eta V^2 = 3.93*10^11 eta V^2. With N >= V^2/4 (R71): eta >= 6.36*10^-14.
*Without R71:* a surface tetrahedron holds at most two degree-3 edges, so 3 E3 <= 2F = V(V-3) and N >= V^2/6: eta >= 4.24*10^-14. So rule R2 (a solver proof) is not needed.
*V0 = 10^6* is enough. For 6 <= V < 10^6: 12d <= 2V^2 - 7V gives eta >= 7/(12V) > 5.8*10^-7. So eta0 = 6.3*10^-14 holds for all V >= 6.
*The numbers of the brief* (137 patterns, eps 3/25, D = 20, L0 = 8, n0 = 12, s0 = 7, rule (iv)): A1 = 12544*12*47*2^8 = 1,811,152,896 and eta0 = 2.6*10^-14.

## 4. Test that could refute the whole (own code, exact signs)
- `t_real.py`: real positions, vectors free. For each real occurrence of a pattern (positions, surface bits, marks as they are) a solver asks if ANY signs of the vectors that obey the three-term relations keep all real facts allowed by P1', P2' right. Stronger than trying vectors, so no climbing over integer vectors was done.
  Run 1: 1732 occurrences of 116 patterns. Run 2: 246 shapes (records up to V = 23, lists for V = 10, 11, own moved shapes), 4610 occurrences of 130 patterns. **All impossible.** Never met: 97, 100, 102, 103, 105, 106, 107.
- `t_star.py`: whole real stars, all vector signs free, no pattern list, no table. 254 shapes, stars of degree 4 to 10: only 83 stars (all of degree 5) allow all facts right, least F = 33/10 (weights of the 137 list). None below 3/25. **Weak for larger degrees: no star of degree >= 7 had all facts right.**
- `t_ctrl.py`: my clauses against integer vectors: 29 parts, equal to the direct computation, also rule (iv) against Cramer; in all 29 some fact was bad, so the "all right" side was not met there.

## 5. Not checked
The fixed points H1 and H2' and the one-tetrahedron table were not recomputed (read: logs of B220, A2, B222). The pattern verdicts were tested only on real positions, not proved again. P686, Theorem A, R2 and the rules of P692 beyond steps 1, 2 were read, with (4.1) and Theorem D taken from B188/B214.

## 6. Files (/home/claude/gap1/B221/work)
geo.py, sgn.py (own geometry, own sign program), pcond.py/.txt, occ.py, occ_all.txt, occ2.py/.txt, t_real.py, real2.txt, t_star.py, star1.txt, star2.txt, t_ctrl.py, ctrl.txt, parp2.py (not run).
