# Lean files for Addenda 50 to 55

> **Since 2026-12-27:** the statement (2C) and the constant 1/8 for all shapes are proved in Lean, with no assumption left, in another folder: [../n4-one-eighth/lean/](../n4-one-eighth/lean/README.md). That folder is complete on its own. It holds copies of the files it needs from here, unchanged. No Lean file here was changed.

Lean 4.37.1, Mathlib v4.37.1 (the versions are fixed in `lean-toolchain` and `lake-manifest.json`). Written by Claude (Anthropic); the readers who compared the statements with the texts were Claude too. **No human has checked the definitions.** No `sorry`, no `native_decide`, no added axioms: the main theorems rest on propext, Classical.choice and Quot.sound. One theorem (`theoremM3`) has two published theorems as hypotheses in its statement; and `cstar_eq_of_twoC` says "(2C) implies", where (2C) is not proved in this folder (it is in `n4-one-eighth`); the other main theorems have no such assumption.

| folder | addendum | main statement, and where to read it | reader |
|---|---|---|---|
| `TwoPolygons/` | Paper 2 | the same nine files as in [../lean-two-polygons/](../lean-two-polygons/README.md) | |
| `LeanShapes/` | 50, 55 | 1/8 ≤ c\* ≤ 1/6, and "the two-groups statement (2C) implies c\* = 1/8" (`cstar_bounds` in `Sixth.lean`, `cstar_eq_of_twoC` in `Lower.lean`; definitions in `Defs.lean`, `Geom.lean`, `Final.lean`); bounds by edge degrees (`SmallShapes.lean`, `Corollaries.lean`, `RowFc.lean`) | B185, B194, S14 |
| `BelowSixth/` | 51 | Theorem 51.4: a constant below 1/6 when all edges are present (`Statement.lean`; `allEdgesBound` in `Final.lean`, `allEdgesBound_better` in `FinalB.lean`) | B360 |
| `Priced/` | 51 | Theorem 51.1(b): 1/6 − 1.54·10⁻⁵ (`Statement.lean`; `priced_bound` in `FinalP.lean`) | B363, B364 |
| `Priced2/` | 51 | Theorem 51.1(a): 1/6 − 3.11·10⁻⁵, the second set of data (`priced_bound2` in `FinalQ.lean`; it uses `Priced/`) | B366 |
| `StraightSph/` | 52 | Theorems 1 and 2, and one set of rays for all fillings (`Statement.lean`, `Final.lean`, `Rays.lean`) | B361, B362 |
| `Grid/` | 53 | the grid theorem (`Statement.lean`, `Final.lean`) | B365 |
| `Curve/` | 54 | Theorem 54.10, one curve (`Statement.lean`, `Final.lean`) | B367 |
| `JThm/` | 54 | Theorem 54.25, Theorem J (`Statement.lean`, `Final.lean`) | B368 |
| `MThree/` | 54 | Theorem 54.8 in one chart (`corollary7`), no assumption; Theorem 54.14 (`theoremM3` in `M3.lean`) **only from the two named assumptions** `FreimanZ` and `FurstenbergKatznelson` in `Quoted.lean` | B369 |

What each statement covers, and what stays on paper, is said in the section on Lean of each addendum. Nothing in this folder alone proves (2C) or the constant 1/8 for all shapes; the proof is in [../n4-one-eighth/lean/](../n4-one-eighth/lean/README.md).

**Credit for `StraightSph/`.** The points A, B, C are those of I. Pak, *Quadratically many almost disjoint triangles in three dimensions* (hexagon:2612.06757). Stripes with cone corners, independent local choices and the division by n! are the method of E. Nevo, F. Santos and S. Wilson, *Many triangulated odd-dimensional spheres* (Math. Ann. 364 (2016), 737–762).

## Build
`lake exe cache get`, then for example `lake build LeanShapes`. The folders `BelowSixth/`, `Priced/` and `Priced2/` hold hundreds of generated files (tables and one proof for each pattern) and take hours on a small machine; the others take minutes.

**What was compiled again.** The `.lean` files here are byte for byte the ones that were compiled where they were written and that the readers named above worked with: all 649 were compared by checksum with those archives on December 26, 2026. On the same day all files of `TwoPolygons/`, `LeanShapes/`, `StraightSph/`, `Curve/`, `Grid/`, `JThm/` and `MThree/` in this combined form were compiled once more, one by one, in a cloud workspace: no error and no `sorry`, and Lean names only propext, Classical.choice and Quot.sound as the axioms behind the main theorems of Addenda 50, 52, 53, 54 and 55. For `BelowSixth/` this second compilation covered only 28 of the 247 files, among them all that `Grid/` uses, and for `Priced/` and `Priced2/` none; these three folders were compiled in full where they were written, and all their files were also replayed there with `leanchecker` (readers B360, B364 and B366 say what they themselves compiled).

**Memory.** `Grid/Seventeen.lean` alone needs more than 11 GB and about seven minutes. On a machine with 16 GB, `lake build Grid` was stopped by the memory limit; compiling one file at a time, dependencies first, went through.

The files were developed in separate folders and are put together here without a change in any `.lean` file. (An earlier version of this folder, commits a077a61 and c7d9ec4 of 26 December 2026, held shortened copies of `LeanShapes/` and `StraightSph/`; these are now replaced by the full files, the ones that the readers and all other folders were compiled with.) The compiler prints a warning on each file that imports Mathlib (about the "module system"); it is harmless.
