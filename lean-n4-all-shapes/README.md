# Lean files for Addenda 50, 51, 52 and 55

Lean 4.37.1, Mathlib v4.37.1 (the versions are fixed in `lean-toolchain` and `lake-manifest.json`). Written by Claude (Anthropic); the readers who compared the statements with the texts were Claude too. **No human has checked the definitions.** No `sorry`, no `native_decide`, no added axioms: the theorems named here rest on propext, Classical.choice and Quot.sound only, and have no unproved assumption.

| folder | addendum | main statement, and where to read it | reader |
|---|---|---|---|
| `TwoPolygons/` | Paper 2 | the same nine files as in [../lean-two-polygons/](../lean-two-polygons/README.md) | |
| `LeanShapes/` | 50, 55 | 1/8 ≤ c\* ≤ 1/6 (`cstar_bounds` in `Sixth.lean`; definitions in `Defs.lean`, `Geom.lean`, `Final.lean`); the sharper form (`bound_1` in `Bounds.lean`); bounds by edge degrees (`Bounds.lean`, `RowO.lean`, `RowT.lean`, `Corollaries.lean`, `RowFc.lean`, `BestSums.lean`, `ClosedSurface2.lean`, `SmallShapes.lean`) | B185, B194, S14 |
| `BelowSixth/` | 51 | Theorem 51.4: a constant below 1/6 when all edges are present (`Statement.lean`; `allEdgesBound` in `Final.lean`, `allEdgesBound_better` in `FinalB.lean`) | B360 |
| `Priced/` | 51 | Theorem 51.1(b): 1/6 − 1.54·10⁻⁵ (`Statement.lean`; `priced_bound` in `FinalP.lean`) | B363, B364 |
| `Priced2/` | 51 | Theorem 51.1(a): 1/6 − 3.11·10⁻⁵, the second set of data (`priced_bound2` in `FinalQ.lean`; it uses `Priced/`) | B366 |
| `StraightSph/` | 52 | Theorem 1 of Addendum 52 (`manySpheres` in `Many.lean`), and one set of rays for all spheres (`oneSet`, `oneSetFillings` in `Rays.lean`); definitions in `Statement.lean` | B361, B362 |

What each statement covers, and what stays on paper, is said in the section on Lean of each addendum. Nothing here proves the constant 1/8 for all shapes.

The readers named in the last column read earlier versions of `LeanShapes/` and `StraightSph/`. Since then declarations that none of the theorems above needs were taken out, some files and one theorem were renamed, and comments were shortened. No statement and no proof that is left was changed. In the comments "the text" and "the page" mean earlier working texts with other numbers; the bounds (1) to (9) and (12) have the numbers of Addendum 55.

**Credit for `StraightSph/`.** The points A, B, C are those of I. Pak, *Quadratically many almost disjoint triangles in three dimensions* (hexagon:2612.06757). Stripes with cone corners, independent local choices and the division by n! are the method of E. Nevo, F. Santos and S. Wilson, *Many triangulated odd-dimensional spheres* (Math. Ann. 364 (2016), 737–762).

## Build
`lake exe cache get`, then for example `lake build LeanShapes`. The folders `BelowSixth/`, `Priced/` and `Priced2/` hold hundreds of generated files (tables and one proof for each pattern) and take hours on a small machine; the others take minutes. If memory runs out, compile one file at a time, dependencies first.

**Still to come.** `BelowSixth/`, `Priced/` and `Priced2/` were checked in Lean before some unrelated parts were removed from `LeanShapes/`, and a full re-run of the published files is still to come.

**What was compiled again.** On December 26, 2026, after the last change, all files of `TwoPolygons/`, `LeanShapes/` and `StraightSph/` were compiled one by one in a cloud workspace: no error and no `sorry`, and Lean names only propext, Classical.choice and Quot.sound as the axioms behind the theorems of Addenda 50, 52 and 55. On top of them 16 files of `BelowSixth/` were compiled (`Statement`, `Rule`, `Levels`, `Relations` and what they need), and 80 of its 247 files on a state of `LeanShapes/` a little earlier that day (it had three more declarations, used by no file here, and other comments). **The other files of `BelowSixth/`, and `Priced/` and `Priced2/`, have not been compiled again with the cleaned `LeanShapes/`.** They are unchanged, and were compiled in full where they were written, with the larger `LeanShapes/` (readers B360, B364, B366); all files of these three folders were also replayed there with `leanchecker`.

The compiler prints a warning on each file that imports Mathlib (about the "module system"); it is harmless.
