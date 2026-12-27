# n = 4, all shapes: the constant is 1/8

Programs and Lean files for the paper *The maximal degree of vertex maps of simplicial 4-polytopes, and edge-disjoint triangular faces* by Laughing Bear.

Everything here was written by AI (Claude, by Anthropic). The readers named B... are separate AI sessions. **No human has checked the proofs, the programs or the definitions in the Lean files.**

| folder | what it is | where the paper uses it |
|---|---|---|
| [`lean/`](lean/README.md) | the complete Lean 4 project: main theorem and facets that are not simplices | "What has been checked, and by whom" and the appendix "The main theorem as it is stated in Lean" |
| [`ztable/`](ztable/README.md) | the finite computation: the table Z is impossible | "How to run the proof again" |
| [`tests/`](tests/README.md) | small tests of single steps; they are not part of any proof | "Tests" in the last appendix |

## What is proved
1. From the surface of a simplicial 4-polytope with n vertices one can choose at most o(n²) triangular faces so that no two of them have a common edge.
2. The largest |degree| of a vertex map of a simplicial 4-polytope with V vertices is (1/8 + o(1))V².
3. A 4-polytope with n vertices, simplicial or not, has only o(n²) facets that are not simplices.

There is no rate in any of the three.

## Two ways to check
- **Lean** checks all three statements. `lean/README.md` says how to build it, where to find each theorem, and what Lean does not cover.
- **A solver** checks the finite computation alone, in less than a minute (`ztable/`). Lean does not need it: it checks its own short version of this computation.

The folder does not need any other folder of this repository. License: MIT (`LICENSE`).
