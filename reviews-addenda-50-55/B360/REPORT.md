# B360: does `Shapes.P707.allEdgesBound` say what P707 says?

**Verdict: SAME WITH REMARKS.** For corners and image vectors in general position the Lean theorem is the Theorem box of P707 (same constant). Going from there to "any shape, any vertex map", and from the signed count to the topological degree, is done on paper only. Nothing is assumed inside Lean.

*Source of the page:* I had no Projects tool. I read the local copy `/home/claude/lean707/in/FINAL2-134-with-P707/FINAL2/P707.md` and cannot confirm that it equals the project doc. I did not read P840 to P844 or proj's *.md files.

## 1. What the Lean theorem says
Let X be at least 6 vectors of 5-space such that any five or fewer are linearly independent and all lie strictly on one side of some hyperplane through 0 (`Config`). A *facet* is a set of 4 vectors on which a linear function vanishes while it is positive on all other vectors of X. Every two vectors of X lie in a common facet (`AllEdges`). C gives each corner a vector of 4-space, and z is a vector of 4-space. For every facet abcd, Ca, Cb, Cc, Cd are independent and z lies in no hyperplane spanned by three of them (`General`). Let d = sum over the facets with z in the open cone of Ca, Cb, Cc, Cd of sign det(a,b,c,d,w) * sign det(Ca,Cb,Cc,Cd), with w = the sum of X (an inner direction). Then |d| <= (1/6 - 22/10^15) |X|^2, over the real numbers.

## 2. Word by word
| P707 | Lean | verdict |
|---|---|---|
| convex shape in 4-space, tetrahedral surface | vectors (p,1), or positive multiples; convex position is not a hypothesis but follows from AllEdges | same, for corners in general position |
| corners general | no five corners on one hyperplane, also away from the surface | stronger hypothesis than "tetrahedral surface"; removed on paper only |
| V >= 6 | 6 <= card X (`5 <= card X` is then redundant) | same |
| joined by an edge | both in one facet | same (every edge of a convex shape lies in a facet) |
| degree | signed count at z, orientation from an inner point | same number up to one global sign, which \|d\| ignores; the identity with the topological degree is on paper |
| any vertex map | `General` | stronger hypothesis; removed on paper only |
| 1/6 - 2.2e-14 | 1/6 - 22/10^15 | same (`all_edges_bound` even gives 1/6 - 4e-12) |

**What general position excludes.** (a) Five corners on a hyperplane. (b) Maps with four dependent image vectors on some facet. (c) Special z.
- For (c), Lean proves that d is the same at all allowed z (`shapeDegree_indep`).
- For (a) and (b), the needed step is: move corners and images slightly; the list of facets and the degree stay. It is standard and I see no gap in it (it needs that 0 is not in the hull of a facet's four images, which a radial map needs anyway). It is not in Lean.
- `exists_total` in Lean only goes from `General` to a still more general map. It does not start from special maps.

## 3. The theorem is not empty
- **Lean (my T1.lean, standard axioms):** for every n >= 6 the cyclic shape with corners (1,i,i^2,i^3,i^4) and the map (-1)^i (1,i,i^2,i^3) satisfies all hypotheses, with degree >= binom(floor((n-1)/2),2) >= 1.
- **Lean (my T2.lean):** the bound restated for points of ordinary 4-space (affinely independent up to five; every pair touched by a supporting hyperplane) follows from `allEdgesBound`. The value of one facet is proved equal to the determinant formula of section 1.
- **Exact arithmetic (check.py), cyclic shapes, V = 6 to 9:**
  - V(V-3)/2 facets, all edges present.
  - The orientation sign agrees with the one obtained only by gluing tetrahedra along triangles.
  - 100 random maps, several z each: no dependence on z.
  - Alternating map: degree 1, 3, 3, 6. Radial projection from the centre: degree 1.

## 4. Soundness checks
- `#print axioms` for `allEdgesBound` and `localBound`: propext, Classical.choice, Quot.sound only. So no sorry and no native_decide.
- 264 project modules are loaded: 231 BelowSixth including Final, 24 LeanShapes, 9 TwoPolygons. In their compiled content (24,721 constants) there is no axiom and no opaque constant. The 26 "unsafe" entries are the compiler's own helpers (`_unsafe_rec`, `_impl`).
- Text search: no sorry, axiom, native_decide, implemented_by, extern, notation, elab, simproc, local instance or set_option debug. There are 4 tactic macros (`reord`, `an`, `permD`, `numw`) and 2 derived DecidableEq; none can change the statement.
- The statement printed with full names and number types uses the intended definitions. One name to know: `Shapes.P707.Real` (Sign5.lean) is a project structure; it comes after Statement.lean and does not touch it.
- Statement, FinalStep and Final re-elaborate without error. No compiled file is older than its source. Mathlib is at tag v4.37.1.

## 5. On P707 but not covered by the theorem
- The passage to special corners and maps, and "signed count = degree" (section 2 above).
- The page's own numbers: A1, 283, 1.119e12, eta >= 2.23e-14, N >= V^2/4 (R71). Lean has its own count: V^2 <= 10^10 (4V^2 - 14V - 24d) for V >= 20, about V^2/6 edges of degree > 3, and 12|d| <= 2V^2 - 7V below 20.
- Section 8 (the history of the checks) and the page's statement of H2' for abstract trees. Lean proves the version for real shapes.
- c*: not part of this theorem. 1/8 <= c* <= 1/6 is a separate Lean theorem, `Shapes.cstar_bounds` (same three axioms). Shapes with missing edges stay open.
- The list of 134 patterns **is** the one in section 9: my pats.py compared all 134 (tetrahedra, triangles with kinds, surface triangles): identical. The ring sides on the page are all in Lean's lists, which may hold more.

## 6. LocalBound
It is a proved theorem (`localBound`), and `allEdgesBound := step2 localBound`. Nothing is left as a hypothesis. As a statement it concerns real shapes with V >= 20, connected parts of the ball, and bad parts of at most 7 tetrahedra.

## How it was checked
- **By machine:** sections 3 and 4, the pattern comparison, the axioms.
- **By reading:** all definitions in sections 1 and 2, `step2`, `one_side`, `count`, `localBound`.
- **Not checked:** the proofs inside the other modules (left to Lean); an independent kernel replay; a rebuild of all modules from source.

**Warning about the running leanchecker job (`lc.sh`).** While my T1.lean ran, the machine ran out of memory and the system killed the checks of **CoverR** and **ShpP3** (kernel log, processes 20232 and 21815). Two checker runs were already active and mine was a third Lean process. Their logs `/tmp/lc_CoverR.log` and `/tmp/lc_ShpP3.log` are empty, just like those of successful runs. Both must be run again; do not count them as passed.
