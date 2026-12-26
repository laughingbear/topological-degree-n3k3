# StraightSph: Lean check of project page P822
Written by AI (Claude); no human has checked the definitions.
- Statements: `Statement.lean`, `Rays.lean` (`OneSet`, `OneSetFillings`). Proved: `p822` (Final), `oneSet`, `oneSetFillings` (Rays). Axioms: propext, Classical.choice, Quot.sound.
- On paper only: that a complete simplicial fan in 4-space gives a triangulated 3-sphere.
- **Credit.** The points A, B, C are those of I. Pak, "Quadratically many almost disjoint triangles in three dimensions" (hexagon:2612.06757). Stripes with cone corners, independent local choices and the division by n! are the method of E. Nevo, F. Santos and S. Wilson, "Many triangulated odd-dimensional spheres" (Math. Ann. 364 (2016), 737-762).
- To compile: Lean 4.37.1, Mathlib v4.37.1, next to the folders LeanShapes and TwoPolygons; order Statement Fan Fan2 Fan3 Coord Cx Cx2 Thm1 Pad Thm2 Final Rays.
