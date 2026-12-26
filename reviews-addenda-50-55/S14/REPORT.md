# S14: review of the Lean check, and the bound with E6 in Lean (2026-12-24)
Work of an AI helper (Claude). A second AI reader has now read the definitions; still no human.

## 1. Verdict on S9: RIGHT AS WRITTEN
The final Lean statements say what the text (S8/PROOF-final.md) says, for shapes and maps in general position. No vacuous hypothesis, no off-by-one, no cut-off subtraction, no division, no wrong quantifier. Nothing has to be repaired in the Lean files. Nothing in S9's report was found to be wrong.

**Wording that may be published about the machine check:**
> The bounds (1) to (9) of Theorem 1 and Corollary 2, the six inequalities of section 4, the statement on best sums, 7.1, and Corollary 3 without its statement on min(p,q) have been checked in Lean 4 (version 4.37.1, with Mathlib v4.37.1), for polytopes and vertex maps in general position, with the degree defined as a signed count at a general point. The proofs use no axioms besides the three standard ones of Lean. Three facts are quoted, not checked: that this count is the topological degree, that polytopes and maps can be moved into general position without changing the facets or the degree, and Bihan's passage from systems of equations to vertex maps. The Lean files were written by an AI (Claude); a second AI instance read every definition, compiled the files again and tested the definitions on concrete polytopes. No human has checked the definitions yet.

If the bounds with E6 are published too, add:
> For polytopes in which all pairs of corners are edges, the bound 192|d| <= 32V^2 - 112V - 10 E4 - 5 E6 has also been checked in Lean (V >= 5), under the same conditions.

Do not write "checked by a human", "independently verified", or "machine-checked" without "in general position". The Lean files for E6 have been read by nobody but their author.

## 2. The definitions, one by one
| definition | says what the text says? | what was looked for |
|---|---|---|
| `Config` | yes: any 5 or fewer independent, all in an open half-space. Also allows positive multiples of (p,1); faces, orientation signs and the theorem do not change | empty? no: the test shapes satisfy it |
| `IsFace`, `IsFacet` | yes: 3 or 4 vectors, a function that is 0 there and > 0 at ALL others | strict sign, t inside X, size: all there |
| `surf`, `.verts`, `hall` | yes; `hall` = no vector lies inside | that `hall` can hold: yes (tests) |
| `D`, `D5`, `orient` | yes: sign of det(a,b,c,d,w), w = sum of X, on the inner side of every facet. One rule for all facets | one overall sign may differ from the text; |d| does not notice |
| `Covers`, `cov`, `Q`, `Qset`, `degree`, `shapeDegree` | yes: signed count of open cones that contain z. `Qset` picks an order of the corners; `Qset_eq` proves that any order gives the same. The value 0 for "no order exists" never occurs, because facets have 4 corners | a degree that is always 0: excluded by tests with d = 2, 3, -3 |
| `Reg`, `General` | yes: for each facet, in every order, 4 images independent and z on no span of 3 | the text asks more (any 4 images); Lean proves the step from this to total general position (`exists_total`) |
| `EdgeOf`, `shapeEdges`, `missing` | yes; `missing` runs over pairs inside X; E + M = V(V-1)/2 proved | |
| `edgeDeg`, `E3`, `E4`, `oddEdges` | yes: tetrahedra that contain e; counted over edges only | I proved again: edgeDeg = size of {t : facet, e in t}, missing = size of {pairs in no facet} |
| `SixBoundsFor` | the six bounds, factor by factor equal to (1) to (6). Printed with all types: V, M, E3, E4, Odd are converted to Z before any subtraction | natural-number subtraction: none |
| `corollary_2`, `corollary_3` | equal to (7), (8), (9) and to Corollary 3; 1/6, 416/19, 432/19 are real divisions; delta may be any real number | min(p,q) missing, as S9 says |
| `SixRows`, `SixBounds`, `best_sums` | equal to the rows (with F = E - V, E = V(V-1)/2 - M) and bounds. "Largest d" of the text = the set of possible d, stated as "exactly if" | |
| `negF`, `Tot`, `Inew`, `newE` (in the row statements) | `negF` = 24q (ordered negative tetrahedra); (S), (Fa) times 48, (T), (Z), (O) times 48, (Fb) times 16: all factors checked by hand | |
| `Surface`, `Orient`, `closed_O`, `closed_O_euler` | 7.1 times 24, for any finite list of tetrahedra with each triangle in exactly two; more general than the text | |

## 3. Rebuild from the archive
- The archive is equal to S9's working folder; the old files are equal to route-1-final.tgz.
- Fresh copy, own output folder: **48 of 49 modules and DegreeBounds.lean compiled from source** (all 16 new files, all 24 old LeanShapes files, 8 of 9 TwoPolygons files), 0 errors, 0 sorry (build1.log). Not compiled again: TwoPolygons/Finite (needs 7 GB); S9's compiled file was used. Mathlib: S9's ready-made files (commit 58f6e1ab, v4.37.1), not rebuilt.
- The printed statements and axioms are equal to S9's list, line by line: only propext, Classical.choice, Quot.sound.
- `leanchecker` replayed all 49 modules (TwoPolygons/Finite included), no error (replay.log). Control: a planted false theorem that hides from the compiler is found by it (neg/Bad.lean).
- Search for sorry, axiom, native_decide, implemented_by, extern, unsafe, skipKernelTC, csimp: none.

## 4. Own tests (S14Check.lean, S14Tests.lean; numbers first computed by my own Python program py/shapes.py)
S14Check finds the facets from the definition by signs of whole-number determinants (without Euler's relation).
| shape | V | M | E3 | E4 | Odd | degree | |
|---|---|---|---|---|---|---|---|
| A | 7 | 1 | 6 | 10 | 10 | 2 | Lean and Python agree in every number |
| B | 7 | 0 | 7 | 7 | 14 | 3 | same |
| D | 8 | 0 | 9 | 7 | 16 | -3 | same; E6 = 5 |

- All hypotheses of Theorem 1 hold for each (theorems `exA`, `exB`, `exD`).
- **Each of the six bounds with 2|d| in place of |d| is refuted** (`no_1` to `no_6`); (2) and (3) with a minus sign before E3 or Odd are refuted; "|d| <= 2" is refuted.

## 5. Task 2: the bound with E6 is machine-checked (NEW, proof files read by nobody else)
RowFc.lean, all shapes with at least 5 corners in which all pairs are edges, no open hypothesis, same three axioms, replayed with leanchecker:
- `bound_E6`: **192|d| <= 32V^2 - 112V - 10 E4 - 5 E6** ((12) of S11/ADDENDUM.md, there for V >= 7);
- `bound_R6`: (R6) 48|d| <= 8V^2 - 28V - E6 and (R46) 288|d| <= 48V^2 - 168V - 10 E4 - 5 E6;
- `rowFc`: (Fc) with I = J = 0, times 96. New definition: `E6` (edges with edgeDeg = 6).
Test on shape D (`exD6`: E4 = 7, E6 = 5, d = -3); with 2|d| it is refuted (`no_E6`). Files: HexLemma (257 lines), SixFan (397), RowFc (250).
Not in Lean: everything for missing edges (Lemma 9, (10), (11)), Lemma 5, Proposition 7, (Fd), 10.5, section 11 of the addendum. The addendum's sentence "nothing here is machine-checked" must be changed for (12), (R6), (R46).

**A shorter proof of Lemma 8 for M = 0 (UNREVIEWED as text, checked in Lean).** It needs no set W, no Lemma 5 and no boundaries.
Let vu have degree 6 and suppose no T in its two fans has j(T) = 1. As in the text each fan has a middle tetrahedron T with three inner sides. The fan of (v,u) has four tetrahedra, so they are T = u135 and its three neighbours u123, u345, u561. Each of the six tetrahedra at vu has its triangle opposite v in one of these four, and not at an inner side; only six triangles are left, so the six tetrahedra at vu are v u i i+1 for a hexagon 1,...,6 (numbers mod 6). The middle tetrahedron of the other fan has pairwise non-adjacent corners in the hexagon, so it is v135 or v246.
*Crossings.* For four corners a,b,c,d in this cyclic order there are positive numbers with αa + γc = βb + δd + λv + μu. (Six vectors in 5-space have a relation; the supporting functions of the tetrahedra at vu give the signs.) Let h be the supporting function of u135: zero there, negative at v, positive elsewhere. Let h' be that of the other middle tetrahedron, negative at u.
*Same middle v135.* Take α1 + γ3 = β2 + δ4 + λv + μu. Applying h gives λ > 0, applying h' gives μ > 0. If 13 is an edge, its supporting function is zero on the left and positive on the right: a contradiction.
*Middle v246.* Suppose 14, 25, 36 are edges with supporting functions f1, f2, f3. The hexagon can be renumbered (turn by two steps, or reflection that keeps 2 and 5) so that f1(v)/f1(u) <= f2(v)/f2(u) <= f3(v)/f3(u).
 Crossing A: α1 + γ4 = β3 + δ5 + λv + μu. By h, λ < 0. By f1, λf1(v) + μf1(u) < 0, hence λf2(v) + μf2(u) < 0. Apply f2: γf2(4) < βf2(3).
 Crossing B: α'6 + γ'3 = β'2 + δ'4 + λ'v + μ'u. By h', μ' < 0. By f3, λ'f3(v) + μ'f3(u) < 0, hence the same with f2. Apply f2: γ'f2(3) < δ'f2(4).
 Together γγ' < βδ'. Now let g be a linear function that is zero at v, u, 2, 5, positive at 3 and 4, negative at 1 and 6. Applied to A and B it gives γg(4) > βg(3) and γ'g(3) > δ'g(4), so γγ' > βδ'. Contradiction. (Such a g exists: a combination of the functions of vu12 and vu23 that is zero at 5; its signs at 6 and 4 follow from the crossing of 51 and 62 and from A.) So one of 14, 25, 36 is not an edge. QED
The same proof shows for shapes with missing edges, if there is no new edge at v or u: if (i) of Lemma 8 fails, then a pair of link corners is a missing edge of P. (It does not give the rest of (ii).)

## 6. Not checked
No line-by-line reading of S9's proofs (Lean does that). S9's short text proofs in its section 5: read, found right ((T), best sums, 7.3). Mathlib and Lean themselves are trusted. The three quoted facts of section 1. Whether the text's prose proofs agree step by step with Lean's.

## 7. Files and how to run again (folder /home/claude/new-ways/second/S14)
READ-THIS.md (guide for a human reader); S14-lean-sources.tgz (my six Lean files, scripts, Python, logs); lean/route-1 (all sources), out (compiled), log, build1.log, build2.log, replay.log, replay2.log.
`./build.sh $(cat order.txt) DegreeBounds $(cat NEW.txt)`, then `./replay.sh ...` (env.sh holds the paths; needs S9's .lake/packages; about 25 minutes on this machine with others running; Finite needs 7 GB).
Order for a publication archive: S9-lean-sources.tgz plus LeanShapes/{HexLemma,SixFan,RowFc,S14Check,S14Tests,S14Tests6}.lean.
