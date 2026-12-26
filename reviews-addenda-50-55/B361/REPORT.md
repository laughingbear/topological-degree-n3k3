# B361: verdict SAME WITH REMARKS
The Lean statements `Theorem1` and `Theorem2` say what Theorems 1 and 2 of P822 section 1 say. I found no error. The remarks are about what is not in the Lean statement, not about mistakes in it.

## 1. What the definitions say
- `cone S`: all sums of the vectors in S with coefficients >= 0.
- `StraightSphere K`: K is a finite set of 4-element sets of vectors in R^4; the four are linearly independent; every vector lies in some cone; two cones meet exactly in the cone over their common corners.
- `corners K`: the union of the 4-element sets, so there are never unused corners.
- `EdgeDisjTris K M`: every member of M is a 3-element subset of a tetrahedron of K; two different members share at most one corner, so no edge.
- `Theorem1`: for every m >= 3 there are such K, M with exactly 3m corners and exactly floor(m^2/2) members.
- `Theorem1all`: for every n >= 9 the same with exactly n corners and floor(floor(n/3)^2/2) members.
- `IsStraightType n A`: A is a complex on the names 0..n-1, all used; different names can be given different vectors so that A becomes a straight sphere.
- `SameType A B`: some renaming of the n corners turns A into B.
- `Theorem2`: for every eps > 0 there is n0 such that for EVERY n >= n0 there is a finite list of straight types with exactly n corners, no two the same up to renaming, with at least 2^((3/64 - eps) n^2) entries (real exponent, base 2, true division 3/64).

## 2. Comparison with section 1
- **Complete simplicial fan: same.** I proved from the definition (T.lean): all smaller faces also meet in their common face (`faces`); 0 is not a corner (`zero_not`); different corners lie on different rays (`rays`); K is not empty (`nonempty`). Flat or degenerate cones are excluded by independence. "Exactly once" on the page must be read as "once, up to common faces"; Lean has the exact version.
- **Triangle of K, no common edge: same.** Members are counted as different sets.
- **V = 3m, floor(m^2/2): same**; floor((3m)^2/18) = floor(m^2/2) is checked in T.lean.
- **Bracket "for other V": covered** by `Theorem1all`. That its number is V^2/18 - O(V) is a line of arithmetic on paper, and correct.
- **Combinatorially different: same** (isomorphism of complexes; every type in the list uses all n corners).
- **(3/64 - o(1)) n^2, all large n: same.** "For every eps, from some n0 on" is what o(1) means here.

## 3. Only on paper
- That a complete simplicial fan is a triangulated 3-sphere (cut the cones with the unit sphere). Standard, but no Lean statement says "sphere"; the name `StraightSphere` is only a name.
- "Every convex shape gives one, not every straight sphere comes from a convex shape."
- Remark B341 (one set of n rays carries 2^((3/64 - o(1))n^2) fillings): NOT in the final statement. `Theorem2` lets each type have its own vectors. Lean does prove the main step (`corners3`: the corner set is the same for all switches), and the proof of `many` uses one common set also after padding, so a statement of its own should be easy to add. Until then, do not call B341, or anything built on it, Lean-checked.
- Section 6: the member list and V = 3m are proved as lemmas; the final statement gives only their numbers.
- Section 7: "edge exactly if switched" is proved (`edge_yes`, `edge_no`). For the number of free switches Lean proves N*floor(N/3), a little less than the page's (N^2-1)/3; for the number of corners it uses the exact count, not the page's bound 8m/3 + 3. The result is the same.
- Section 7, "Not claimed" (comparison with all 3-spheres): not in Lean. Section 9 (edge and tetrahedron numbers): not in Lean.
- Sections 8 and 10 are not in my copy of the page, so I did not compare them; nothing in the Lean statement goes beyond section 1.

## 4. Own exact computation (integers; check.py, big.py)
I built the complex from the Lean definitions (`cell`, `gR`, `gT`, `G`, `cap`, `K`). For A_i with i < 0 I used a positive multiple (same ray).
- **Rule 2**, m = 3..7 with M = 1 and 2, m = 8..12 with M = 1: (V, E, tetrahedra, members) equal section 9 in all ten cases.
- **Rule 3**, n = 4, 5 (all 2 and 8 choices), n = 6, 7 (8 choices each): all choices give different complexes on the same corners; the edge test holds; V is as in Lean.
- **In every case:** all determinants > 0; no tetrahedron twice; every triangle in exactly two tetrahedra; Euler number 0; the link of every corner is a 2-sphere; random directions, and one inner point of every tetrahedron, covered exactly once. No problem found.

## 5. Lean checks
- I compiled all 11 files again from source into my own folder: no error, no `sorry`. TwoPolygons, LeanShapes and Mathlib were taken as already compiled.
- `leanchecker` (second check by the kernel) on the 11 files: all passed.
- `#print axioms Straight.p822`: propext, Classical.choice, Quot.sound. These are the usual ones of Lean; no `sorryAx`, no compiler trust.
- Scan of all 1488 constants of the project files that are loaded: no axiom, nothing unsafe or partial, no instance except four automatic size instances. No notation, syntax or macro in StraightSph; one tactic macro (`reord`) in LeanShapes/Moves.lean, which cannot change a statement.
- I printed the statements as Lean stored them, with types: no name is shadowed; `D` does not occur in them.

## Machine-checked / read / not checked
- **Machine-checked:** section 5; the facts in T.lean; the finite cases in section 4 (Python).
- **Read:** Statement, Final, Coord, Thm1, Pad, Thm2, and the definitions in Cx, Cx2, Fan. V4, corners, stripe rules 2 and 3 and the members agree with sections 2, 6, 7 of the page (labels start at 0 in Lean).
- **Not checked by eye:** the proofs in Cx, Cx2, Fan, Fan2, Fan3 (the kernel checks them); novelty; P846 (not opened, as told).

## Second look (exact text)
My first copy, `P822.md`, was labelled "verbatim" but was abridged. Sections 1 to 5 above were written from it. I have now read `P822-exact-sections.md` (exact text of sections 1, 6, 7; parts of 2, 4, 10) against the Lean files, by reading only, with no new runs. **Verdict unchanged: SAME WITH REMARKS.**
- **Section 1 was shortened too.** Theorems 1 and 2 are word for word the same, but the line "In print ... So Theorem 2 settles the order of the exponent" was missing, and so were the last sentences of "In plain words".
- **New remark, not in Lean:** the upper bound 2^(O(n^2)) and the earlier lower bound (Nevo, Santos, Wilson). So "settles the order of the exponent" rests on the literature; Lean proves only the lower bound. Also not stated in Lean: "the edge-disjoint triangle statement is FALSE for straight spheres" (it follows from Theorem 1 on paper), and the sentences on (LOW*) and (NB).
- **Sections 2 and 4 agree:** the inequalities for P_j + R_k and the products a_i c_k are lemmas in Coord; the signs in T, G and K = T - o*G match (`cap` swaps two corners for the minus sign).
- **Section 6 agrees:** same stripe numbers for m even and odd (`I2`), same three cases for the members (`mbr_tri`). Wording on the page: in the case j = 1, k = m, "the near triangle B_1B_2C_m has number i + 1" is the number of its CELL Q(1,m-1); in the d of the sentence before, the triangle has d = i. It is near either way, so nothing breaks.
- **Section 7 agrees:** the same four cells with e, e-1, e-1, e-2, the last three in stripe e - 2 (`edge_no`, v1 to v4). `edge_no` goes through all tetrahedra, so the bracket "Edges B C of K lie on triangles of some border" is not needed as an assumption. B341 is still not in the final statement.
- **Section 10** (cuts through the centre) is not in Lean. Section 8 I have still not seen.
