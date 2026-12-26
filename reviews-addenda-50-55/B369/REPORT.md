# B369: page P833 against its Lean version (folder MThree)

## Verdict: SAME WITH REMARKS
`theoremM3 : FreimanZ -> FurstenbergKatznelson -> TheoremM3` says what the page says about M3, given exactly two named published theorems. The remarks do not touch the truth of anything.

## Point 3, the two assumptions: both are TRUE published theorems, stated NOT stronger than published; no border case makes them false
Wording seen through a fetch tool that answers in a machine summary (I did not see the raw pages):
- MIT 18.217 notes, ch. 7, Theorem 7.11: A finite in Z, |A+A| <= K|A|; then A lies in a GAP of dimension <= d(K) and size <= f(K)|A|. GAP = {x0 + sum l_i x_i, 0 <= l_i < L_i}; size = product of the L_i; proper not required. (In the printed book this is Theorem 7.1.10.)
- Fox and Zhao, arXiv 1307.4679, Theorem 2: d a positive integer, v_1..v_k in Z^d, delta > 0; for N large every A in [N]^d with |A| >= delta N^d contains a + t v_1, ..., a + t v_k, a in Z^d, t a positive integer; [N] = {1..N}.

**Checked in Lean** (`Check369.lean`, no error, standard axioms): I wrote both theorems down again, only for the normal cases (`PubFreiman`: K >= 1, all L_i >= 1; `PubFK`: d >= 1, k >= 1, delta <= 1, N >= 1), and proved `PubFreiman -> FreimanZ`, `PubFK -> FurstenbergKatznelson`, hence `m3_of_pub : PubFreiman -> PubFK -> TheoremM3`. So the border cases add nothing:

| case | what happens |
|---|---|
| K < 1 or negative | no nonempty A satisfies |A+A| <= K|A|; empty statement |
| K = 1 | only one-point sets; d = 0, empty product 1, fine |
| A empty | excluded by `A.Nonempty` (published wording leaves this silent) |
| N_i = 0 | impossible, A is not empty; N_i = 1 is harmless. Allowing 0 only makes the assumption weaker |
| d = 0 (FK) | the space has one point; delta <= |A| forces A to be that point; true with t = 1 |
| k = 0 | nothing to show |
| N = 0 | the empty set WOULD be a counterexample for d, k >= 1, but N0 may be chosen >= 1. The order "exists N0, for all N >= N0" saves it (the bad case is also in the file) |
| delta > 1 | no such A for N >= 1 |
| equal, zero or negative v_j | allowed in the published form too |

Order of quantifiers: D, C depend on K only; N0 on d, k, v, delta only. Both as published.
The two theorems themselves are of course not proved here; that is the open part of the Lean version.

## Point 1: TheoremM3 = the page's statement. Yes
- Vectors (1,0,p), (0,1,q), (1,1,w) in R x R x R^3 = R^5, p, q, w in R^3 arbitrary.
- Strict face: a linear function, 0 at the three corners, > 0 at every other vector of all three groups.
- `Disj`: no two different members share two corners. It speaks of indices, not vectors; for strict faces this is the same, since a vector listed twice can never be a corner.
- o(n^2): for every c > 0 there is n0 (dependent on c only), for all n >= n0, groups of AT MOST n vectors, |M| <= c n^2.
- No silent assumption: no condition of general position, no (DIR), no flat group, no independence of the three corners. All three groups may be of different size or empty. The face condition can hold (small 2+2+2 example in `Check369.lean`).

## Point 2: Corollary7 = Corollary 7 of the page. Yes
Setting (H) with t_x = 1: p, q, w affine on the plane; member = point v where p alone and q alone is smallest, F_x(v) = 0 > F_y(v). (DIR) = one e with e.grad(p + q - w) > 0 for ALL p, q, x. Bound 4|X| + 39 (|P||Q||X|)^(1/2), same constants. No assumption used, no general position in the statement. Only the one-chart form is there; the sentence "for M3 itself at most twice this" is not.

## Point 4: nothing else assumed
- I rebuilt all 12 MThree files into my own folder; all compile.
- `theoremM3`, `Shapes.Grid.grid_theorem`, `corollary7`, `thm10`, `no_grid`, `bsg`, `near`: [propext, Classical.choice, Quot.sound].
- No `sorry`, `axiom`, `native_decide` in MThree, Curve, JThm, Grid, TwoPolygons, LeanShapes, BelowSixth; no axiom declared in any of the project files that M3 imports.
- `leanchecker` (replay by the kernel) passes for the 12 MThree modules, for all Grid modules except RuleC and Seventeen, and for Curve.Final and JThm.Final. The files outside MThree I did not rebuild; the .olean of Curve, JThm, Grid, TwoPolygons are newer than their sources.
- Types: `theoremM3 : FreimanZ -> FurstenbergKatznelson -> TheoremM3`; `grid_theorem : GridTheorem`, that is: exists M, for all a : Z -> R^4, b, c : N -> R^4, not FreeGrid M a b c.

## Point 5: what is not covered, and other routes
NOT in Lean (in MThree): Corollary 8 (one flat group, n^(3/2) log n); Theorem 6 with free t_x and with a general number N of arcs; section 2 (examples without DIR); Theorem 9 WITH its rate; "at most twice" for M3; sections 4 to 7; the tests.
Other routes:
1. Corollary 7: a pair of walls serves at most 5 arcs (`five`), and at most 2|X| arcs (`arcs_le`), Davenport-Schinzel proved, not quoted. General position is made and removed inside the proof (`Cor7.lean`).
2. Theorem 9: only the weak form (`Sys.near`): for every eps there is L such that at most eps n^2 members have max D >= L. Halving inside blocks instead of cutting the merged list. Enough for Theorem 10.
3. Theorem 10: own bookkeeping of the scales (`tr_most`, `scale`, `ints`). Balog-Szemeredi-Gowers with the density kept (R4) is PROVED (`bsg`); Pluennecke and Hales-Jewett come from Mathlib.
4. R1: the first axis is chosen first, so that p + q - w of each member has slope not 0, and then the small move is made in the plane, not in R^5 (`stay1`, `exists_gen`). Members with p + q = w: at most |X|, as on the page.

## Remarks on the page (none is a mathematical error of the result)
- P833.md, second line: "This chain itself is not in Lean" is out of date. Suggested: "in Lean, given Freiman's theorem in Z and Furstenberg-Katznelson".
- Lemma A: "it meets the convex graph g_x at most twice" needs general position: a line can lie along a piece of the graph. The page has the small moves in "Setting (H)", but does not say so at this place. Lean does it explicitly (`GW`, `fin_ties`).
- Step (5) says "at most 43 values", R3 says 42. 42 is right (-1 to 40); 43 is a true but looser bound.
- Theorem 9 with the rate C (log L) L^(-1/2) rests on hand proofs only.
- Quoted.lean cites Theorem 7.11; the extra word `A.Nonempty` could be mentioned in its comment.

## Files, all in /home/claude/lean707/B369
Check369.lean, check369.log, Clo.lean, build.sh, olean/. The folder arch/ (earlier readers' reports) was not opened. patch.py: only its beginning was looked at (edits of the page).
