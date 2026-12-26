# Review B185: do the Lean statements say what we mean? (2026-12-24)

## 1. Result in five lines
1. Yes. Every definition says what P672 section 0 and QUESTION.md say. No wrong definition and no trick was found.
2. All 28 files were rebuilt from source. No unproved step; only the three standard axioms of Lean are used.
3. "(2C) implies c* = 1/8", "(2C) iff (LOW*)" and "c* >= 1/8" are therefore proved for all convex shapes in general position.
4. A Lean proof of `TwoC` would settle c* = 1/8, given two textbook facts (section 4). A disproof of `TwoC` would settle nothing about c*.
5. Repairs are wording only (section 5). (2C) itself stays OPEN.

## 2. Checkpoint
The brief names no separate checkpoint. All four tasks were done.

## 3. The definitions, line by line
"Derived" = I worked it out again myself. "Lean" = proved in the files, which I rebuilt, but I did not re-derive the proof. "Test" = my own test, section 6.
| definition | in plain words | is it what is meant? empty or trivial? |
|---|---|---|
| `Config` | finite set of vectors in 5-space, any at most 5 independent, all on the positive side of one linear function | Yes (derived). Exists for every size (Lean: `cyc_config`) |
| `IsFace`, `IsFacet` | 3 (or 4) vectors of X where a linear function is 0, and it is > 0 on all others | Yes (derived). Can fail: {0,2,4} of 6 points is not a face (Lean) |
| `LinFam` | set of faces, two different ones share at most one corner | Yes (derived) |
| `TwoOne` | triangle {a,a',b}, a and a' in A, b in B | Yes. a = a' is not excluded here, but a face has 3 corners, so it cannot happen (derived) |
| `famSizes2`, `lam2` | sizes of such families with A in O1, B in O2, at most n vectors; the largest one | Yes (derived). The set contains 0 and is bounded by n(n-1)/6, so the sup is a true maximum (Lean: `lam2_mem`). At least 1 for n >= 3 in all neighbourhoods (Lean) |
| `TwoC` | there are neighbourhoods of e1, e2 with lam2(n)/n^2 -> 0 | Yes. Order of quantifiers is right: neighbourhoods first, then n. "Neighbourhoods" for "balls" makes no difference (`twoC_all`, Lean). Unfolded in Test A: only large n matter, so no small case makes it false |
| `surf` | the list of all facets; each triangle in exactly two | Yes (Lean) |
| `D5`, `orient` | sign of det(a,b,c,d,w), w = sum of all vectors | Yes (derived): w lies strictly inside, since every supporting function is > 0 at w; so this is the usual boundary orientation. Swapping two corners, or crossing a triangle, changes the sign as it must |
| `Reg`, `General` | the four image vectors of each facet are independent; z is in no 3-space through three of them | Yes (derived). This is QUESTION's condition plus "z generic". Can be met (Lean, and Test F) |
| `Covers`, `cov` | z is a strictly positive combination of the four images; then the sign of their determinant, else 0 | Yes (derived) |
| `Q`, `Qset`, `degree`, `shapeDegree` | sum over facets of orientation sign times `cov` | Yes (derived). The chosen order of the corners does not matter (`Q_perm`, Lean). Any such order exists, so the fallback value 0 is never used for a facet |
| `degSizes`, `maxDeg` | absolute degrees of all shapes with exactly n true corners, all maps, all z; the largest | Yes. Inner points are excluded by `verts = X` (Test D). Bounded by n^2/2 and non-empty for n >= 5, so a true maximum; for n < 5 it is 0, which does not matter |
| `cstar` | upper limit of maxDeg(n)/n^2 | Yes. The ratio lies in [0, 1/2], so no fallback value of `limsup` occurs; n = 0 (division by zero) does not matter. QUESTION says "limit", see section 5 |
Natural-number subtraction occurs in `3 * D - 5` and `(n-1)/2`. For D = 1 the first gives 0, which is right, as every edge lies in at least one tetrahedron. No harm.

**Statements.** `L_le_blocks` is the explicit inequality of P672 section 4, term by term. `twoC_iff_lowstar`, `degree_bound_of_twoC`, `cstar_eq_of_twoC` have no hidden hypothesis: (2C) is the only one. `le_cstar` has none. `degree_le` agrees with the report and even allows inner points in X.

**Verdicts.** (2C) <=> (LOW*): correct. (2C) => c* = 1/8: correct. c* >= 1/8: correct. Explicit degree bound: correct. The report's text: correct after the wording repairs in section 5.

## 4. What stays outside Lean
1. **The signed count is the degree and does not depend on z.** Standard. I derived the independence: when z crosses the image of one triangle, only its two tetrahedra change. Their orientation signs are opposite, so either one loses what the other gains, or both change by opposite amounts. For `cstar` this gap is small anyway, because `maxDeg` takes the largest value over all z.
2. **General position of the corners.** Standard, derived: in a simplicial shape every facet has 4 independent vectors and a supporting function > 0 on all others. This survives a small move of the corners. The moved facets already form a closed surface, so there are no others. The facet list, the signs and hence the degree stay the same. EXACT example: the cross-polytope (8 corners, not in general position) keeps its 16 facets and signs. Conversely, every shape in Lean is a simplicial 4-polytope: divide each vector by its value under the positive function.
3. **Bihan's passage** from equation systems to vertex maps. My folder has no text on it, so I can NOT confirm it. A proof of `TwoC` settles the question in QUESTION.md; the claim about Bihan's original question needs a source.
4. **The converse.** `TwoC` false does not give c* > 1/8. Lean and the report say nothing else.

## 5. Repairs (wording only)
1. QUESTION.md says "limit", Lean uses the upper limit. Under (2C) the limit exists and equals 1/8 (Test B, proved in Lean). Without (2C) the existence of the limit is not shown. Write "upper limit" in QUESTION.md.
2. Report 3a, row `lemma1`: conditions are missing in the summary: u > 0 on A, v > 0 on B, A and B disjoint, u and v independent. The Lean statement has them, and they are met where it is used.
3. Report 3c.3 should say that Bihan's passage is unreviewed here, not only "not in Lean".

## 6. Rebuild and tests
**Search for tricks** (sorry, axiom, native_decide, unsafe, implemented_by, extern, csimp, notation, instances, options): none that matters. Found: options for time and depth limits and for style warnings; `decide +kernel` (checked by the kernel, no extra axiom); four short proof macros (`an`, `permD`, `numw`, `reord`); `D` marked irreducible after its formula is proved.
**Rebuild:** all 9 TwoPolygons and 18 LeanShapes files and LeanShapes.lean, from source, plain `lean`, only into my `build/`: 6 min 55 s, no error. All 20 theorems of the axioms list depend only on propext, Classical.choice, Quot.sound. Not repeated or not checkable from my folder: the `leanchecker` replay and the SHA256 comparison of TwoPolygons.
**Own Lean tests** (all pass, same three axioms):
- A `twoC_plain`: (2C) without sup, limit or little-o: for every eps there is n0 so that every single family with n >= n0 has at most eps n^2 members.
- B `limit_of_twoC`: under (2C) maxDeg(n)/n^2 converges to 1/8.
- C `degree_zero_halfspace`: images in one open half-space and z not in it: degree 0, for every shape.
- D `inner_point_excluded`: a point inside five others makes `verts = X` fail.
- E `simp5_facets`: the shape with 5 corners has 5 facets.
- F `simp5_degree_one`, `one_mem_degSizes`: its "look from the centre" map has degree exactly 1, and all side conditions of `degSizes` hold together.
**Own EXACT test** (`exact_degree.py`, a second program for the same definition): 25 random shapes with 5 to 9 points. Looking from an inside point always gives +1, from an outside point 0. Random maps: never dependent on z (8 points each), 9 of 25 not 0.
**Run again:** `./rebuild.sh`, then `lean mytests/T1.lean`, `lean mytests/T2.lean` with the LEAN_PATH of rebuild.sh; `python3 mytests/exact_degree.py`.

## 7. What did not work
Nothing in the claims failed. My first version of test F had proof errors of my own; repaired. I did not re-derive the proofs of L12, L13, the sweep argument or the linking bound: for these I rely on Lean.

## 8. Next step
Fix the three wordings; add a source for Bihan's passage; if a paper is planned, put tests A and B into the Lean project.
