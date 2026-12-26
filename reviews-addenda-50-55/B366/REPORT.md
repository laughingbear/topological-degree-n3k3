# B366: P882 (CERT2) against its Lean proof
**Verdict: SAME WITH REMARKS.** The Lean theorem is the theorem of P882. No hypothesis is left. The remarks are small; none touches the result.

## 1. The statement
`Shapes.P707.Priced.D2.priced_bound2 : PricedBound (523987 / 20000000)` (Priced2/FinalQ.lean). Unfolded: for every finite set X of vectors of R^5 with `Config X`, every C : R^5 -> R^4 and z in R^4, if |X| >= 7, `AllEdges X` and `General X C z`, then |shapeDegree X C z| <= (1/6 - e/840) |X|^2.
- `Config`: any at most five vectors of X are independent, and all lie in an open half-space. This is a point set in general position in R^4, written with cones over it.
- `AllEdges`: every two different corners lie in a common surface tetrahedron (`EdgeOf`, `IsFacet`).
- `shapeDegree`: sum over the surface tetrahedra whose image cone contains z of (orientation sign) x (sign of the image determinant).
- Number: e/840 = 523987/16800000000 = 3.11897...*10^-5, so it is at least 3.11*10^-5 as the page says. I also proved the written-out statement with 3.118*10^-5 from `priced_bound2` in my file Chk.lean; it compiles.
- Conditions named in Lean and not in the theorem box of P882: general position of the corners (`Config`), and general position of map and counting point (`General`). P881 states general position of corners and vectors. The point z is explicit only in Lean. `General` asks for less than the page: only for the four corners of each surface tetrahedron, not for all fours. `5 <= |X|` follows from `7 <= |X|`.

## 2. Weights and patterns (own program my_cmp.py, output cmp.out)
It pairs row i of the page with entry i of `pats114`; it does not use the author's map file.
- 15 of 15 weights equal; eps equal, and eps = c0/2 - al - be exactly.
- 114 rows, 114 entries, all different. No difference in number of corners, price, tetrahedra, triangles with their kinds, hidden faces, ring sides. Prices: 104 times 1, 6 times 2, 4 times 3.
- The compiled objects (printed by Lean, dump.txt) equal the source text, 114 of 114. The two copies of the page table are equal.
- `D1_pats` (by `rfl`) ties the 149 rows of the finite check of (H) to these same 114 patterns and prices.
Differences of form only:
- a) Lean lists 120 ring sides (78 rows) that the page does not write. Each lies in listed triangles of both fans, so it is a ring side by repair R2 of P881.
- b) Lean does not store which diagonal of a tetrahedron belongs to which fan (the order a,b,c,d on the page). The author's cmp114.py sorts the corners and does not mention this. In all 114 rows the listed triangles and the gluing fix the diagonals, and they agree with the page.
- c) A mark is stored as "hidden face in the surface + two ring sides"; pattern (5) then follows from "clean". Row 35 of the page names triangle q3.4.5 twice (`q3.4.5:*` and `surf-q3.4.5`); harmless.

## 3. (P-price), (H), budgets
- `pprice_cert2 : PPrice LCert2` and `hfin_cert2 : HFin Q.cert2 LCert2` are theorems without hypotheses. `HFin` speaks of every real star of degree other than 3, so all degrees >= 4.
- `LCert2` = the 114 patterns plus the excluded types of one tetrahedron at price 3, as in P881 sections 7 and 9 (R3).
- The budget for pairs that are not clean (`Q.Budget.om`, Priced2/HandQ.lean) has the condition `1 <= j`. My own exact count: all cases with j >= 1 hold (least slack 9*10^-7); at j = 0 one fails with slack -7.0407 (sign of lambda_v negative, a = 4, n = 0). This confirms B403.
- CERT2 has c0 < 0, and `Priced.Budget` of CERT1 asks 0 <= c0. HandQ.lean therefore proves the hand part again without that condition (new: `one_inner`, `pairs3_ge`, the exact count of hole pairs with j = 1). The page never asks for c0 >= 0.
- V = 7 is done by the known bound 12|d| <= 2V^2 - 7V, as P881 says; it is a theorem here (`twelve_degree_le`).

## 4. Axioms
Text search in Priced, Priced2, BelowSixth, LeanShapes, TwoPolygons (all they import besides Mathlib): no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, or kernel switch. The large checks use `decide +kernel`. No compiled file is older than its source. Output of my Chk.lean:
```
'pp' depends on axioms: [propext, Classical.choice, Quot.sound]          (= pprice_cert2)
'hf' depends on axioms: [propext, Classical.choice, Quot.sound]          (= hfin_cert2)
'Shapes.P707.Priced.D2.priced_bound2' depends on axioms: [propext, Classical.choice, Quot.sound]
```
I did not recompile the PQ or C2 files. The second kernel run (`leanchecker`, not mine) was still going when I finished: 31 of 91 files of Priced2 done, all with exit 0.

## 5. What stays on paper; errors on P882
On paper only:
- that the signed count `shapeDegree` is the usual degree of a map between 3-spheres, and that shapes in R^4 are the cones used in Lean;
- (H) for all abstract labelled trees, which the page claims; Lean proves it for real stars, and that is all the theorem needs;
- the least total 0.0002515, "every one of the 114 is needed", and the remarks and guesses of section 3 of P882.
Shapes with missing edges are not covered, on the page or in Lean.
Lean found nothing wrong in the mathematics of P882. The words "**NOT Lean-checked**" in its first paragraph are now out of date.
