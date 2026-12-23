# Lean proof: two polygons on S^3 link at most L·L'/4 times, and |deg| <= V^2/8 on C(V,4)

Lean 4.37.1, Mathlib v4.37.1. Build: `lake exe cache get && lake build` (about 5 minutes after the download).
No `sorry`, no `native_decide`, no added axioms: `#print axioms` gives only `propext`, `Classical.choice`, `Quot.sound`.
All modules were also replayed with `leanchecker`.

## Statements (file `TwoPolygons/Final.lean`)
Vectors are in `Fin 4 → ℝ`. `Covers a b c d z`: z is a combination of a, b, c, d with positive coefficients.
`cov a b c d z`: the sign of det(a,b,c,d) if `Covers a b c d z`, otherwise 0.
`Reg a b c d z`: det(a,b,c,d) and the four determinants with one vector replaced by z are nonzero.

* `linking_bound`: L, L' >= 3, `a : ZMod L → V4`, `b : ZMod L' → V4`, `Reg` for all pairs of edges. Then
  `4 * |∑ i, ∑ j, cov (a i) (a (i+1)) (b j) (b (j+1)) z| ≤ L * L'`.
* `degree_bound_once`: V >= 5, `C : ZMod V → V4`, all facet minors nonzero, z not in the span of three vertices of a facet. Then
  `8 * |∑ (pairs j < i), cov (C i) (C (i+1)) (C j) (C (j+1)) z| ≤ V^2`.

## What the sums mean (this part is standard and is NOT formalised)
* z = αp + βq + γc + δd with positive coefficients says that the arc [p,q] meets the triangle (z,-c,-d). So the double sum counts, with
  signs, the crossings of the polygon a with the cone from z over the antipode of b: it is lk(a, -b).
* For a = b = C, the pairs that are not facets of the cyclic polytope contribute 0, and the sum over the facets is the signed number of
  facets whose image cone contains z: the degree of the vertex map.
* Not formalised either: the passage from polynomial systems to vertex maps (Bihan), and the examples showing that 1/8 is best possible.
* Test in floating point: for the known extremal polygons, V = 5, 7, 9, 11, 13, the sum is 1, 3, 6, 10, 15 = (V-1)(V-3)/8 at every z tried.

## Files
| file | content |
|---|---|
| Signs | 4x4 determinants, Grassmann-Pluecker relation |
| Finite | the 15 sign relations of six vectors; boundary of a tetrahedron |
| Finite2 | symmetry of the linking number for one pair of edges; lunes; Proposition 3 (`two_triple`) |
| Zig, ThmZ | Theorem Z for polygons in general position (zigzag filling, four choices of signs) |
| Perturb, ZClosed | general position by small changes; Theorem Z for a closed polygon and arbitrary spheres (`Z_closed`) |
| Main | Lemma 1, Theorem Z for the skip polygons, Theorem 1 in general position (`main_generic`) |
| Final | removal of general position; the statements above |
