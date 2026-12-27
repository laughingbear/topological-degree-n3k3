# The Lean project

Lean 4.37.1, Mathlib v4.37.1 (fixed in `lean-toolchain` and `lake-manifest.json`). 189 files and two test files. No `sorry`, no `native_decide`, no axiom of our own.

    lake exe cache get          # ready-made Mathlib files
    python3 build.py            # compiles everything, one file at a time
    python3 build.py --check    # optional: the kernel a second time over every file

Please use `build.py`, not `lake build`. For this folder the records that lake writes for each file grow to a gigabyte, and it stops with a stack overflow; that is a limit of the tool, not an error in a proof.

On December 27, 2026 this folder was built from a clean start, on its own, with `build.py -j 2` on two cores and 16 GB of memory, in less than half an hour: all 191 files, no error. The second kernel run (`--check`) passed for all of them.

The end statements:

    theorem Shapes.UPMain.final : LOWstar ∧ TwoC ∧ cstar = 1 / 8        -- Bend/UPMain.lean
    theorem Shapes.Eri.erickson_sets : EricksonSets                      -- Bend/EriMain.lean

Lean prints the axioms they use: `propext`, `Classical.choice`, `Quot.sound`.

## Read these first
A human has to read the definitions; none has done so yet. They are printed and explained in the paper, and stand here:

| definitions | file |
|---|---|
| `Config`, `IsFace`, `LinFam`, `L`, `LOWstar`, `lam2`, `TwoC` | `LeanShapes/Defs.lean` |
| `Surface`; `IsFacet`, `surf` | `LeanShapes/Complex.lean`; `LeanShapes/Geom.lean` |
| `cov`, `Reg` | `TwoPolygons/Final.lean` |
| `degree` | `LeanShapes/Grid.lean` |
| `orient`, `General`, `shapeDegree`, `degSizes`, `maxDeg`, `cstar` | `LeanShapes/Final.lean` |
| `Facets`, `IsSimplex`, `EricksonSets` | `Bend/EriDef.lean` |

## Where the theorems are

| in the paper | name | file |
|---|---|---|
| few edge-disjoint triangles give 1/8 (from the third paper) | `degree_le`; `cstar_eq_of_twoC` | `LeanShapes/Final.lean`; `LeanShapes/Lower.lean` |
| reduction to two clusters | `L_le_blocks`, `twoC_iff_lowstar` | `LeanShapes/Reduction.lean` |
| removing the uphill direction, Step 1 | `theorem18to20` | `Bend/Final66.lean` |
| the same, Step 2 | `theorem21` | `Bend/Main21.lean` |
| the same, Step 3 and the theorem | `theorem26` | `Bend/MainM.lean` |
| count and Cut Lemma | `theorem1U`, `cut_lemmaU` | `Bend/UPCut.lean` |
| the table Z: list of 439 clauses and its refutation | `zC_ok` | `Bend/UPTabC.lean` |
| the table Z is impossible | `z_table`; `no_ZTable` | `Bend/UPTabG.lean`; `Bend/UPMain.lean` |
| every dense order that can be cut contains Z | `theorem_A` | `Bend/UPMain.lean` (proof: `Bend/UPOrd.lean`, `Bend/UPCnt.lean`) |
| three groups with an uphill direction | `theoremB`, `upBoth_small` | `Bend/UPUp.lean` |
| three groups without it; main theorem | `settingS`; `lowstar`, `twoC`, `cstar_eq` | `Bend/UPFin.lean` |
| facets that are not simplices | `erickson`, `erickson_sets`; `erickson_explicit` | `Bend/EriMain.lean`; `Bend/EriCor.lean` |
| edges that do not lie in four facets | `edges_not_four` | `Bend/EriCor.lean` |
| the quotient tends to 1/8 (an ordinary limit) | `B637.lim` | `Checks/Limit.lean` |
| polytopes with a facet that is not a simplex exist for every n ≥ 6 | see the file | `Checks/Facets.lean` |

## What Lean does not cover
- whether the definitions say what is meant;
- that the signed count is the topological degree, and that vertices and maps can be moved a little into general position (both proved on paper in the appendix on Lean);
- Bihan's passage from systems of equations to vertex maps;
- for facets that are not simplices: the inequality with the constants of the paper, the dual form, and the statement on edges for vertices in special position.

For some steps Lean takes another way than the printed proof. The paper says where.

## Labels in the comments
Comments in the files contain labels like P1099. They are numbers of our work notes, which are not needed to read or check anything. The files are exactly the ones that were checked, so the labels were left in:

| label | part of the paper |
|---|---|
| P672 | reduction to two clusters |
| P1066, P1082, P1088, P1099 | removing the uphill direction, Steps 1, 2, 3 |
| P1104 | the plane picture, count and Cut Lemma |
| P1121, P1128 | the table Z, orders, main theorem |
| P1131 (files `Eri...`) | facets that are not simplices |
| others | earlier results that these files use as lemmas |

`TwoPolygons/`, `LeanShapes/`, `BelowSixth/`, `Grid/`, `Curve/` and `JThm/` hold only the files needed here. They are the same as in `lean-n4-all-shapes/` of this repository.
