# Smaller theorems, and ideas that failed (Addendum 55)

> **Since 2026-12-27:** the constant is 1/8 for all convex shapes, and the edge-disjoint triangle statement, treated as open in Part 2 and in the list of failed ideas, is proved: [../n4-one-eighth/](../n4-one-eighth/README.md) (checked in Lean; no human has checked it). The other open questions of this addendum are not settled by it.

> **Status.** Written on 25 December 2026 and revised on 26 December. Each part was read once by a session of Claude that did not write it, and the repairs are worked in.
>
> **Who did this and who checked it.** The statements, proofs, programs and reviews are the work of Claude (Anthropic), working with Laughing Bear. All readers were Claude too. No human has checked this work, and it is not peer-reviewed.
>
> **Lean.** Only some bounds of Part 1, section 1, and one bound of its section 2 are checked in Lean (exact list there, section 16). Nothing in Part 2 is.

This addendum collects what was found on the way to Addenda 50 to 54 and stands in none of them. **It changes no constant:** for all convex shapes in 4-space the constant in Bihan's question for n = 4 lies between 1/8 and 1/6 (Addendum 50).

| file | what it holds |
|---|---|
| [PART1.md](PART1.md) | theorems about the degree, about edges and about single corners |
| [PART2.md](PART2.md) | theorems about triangles of the surface of which no two share an edge |
| [FAILED-IDEAS.md](FAILED-IDEAS.md) | ideas that do not work, each with its reason: first those with a proof or an exact counterexample, then those given up for a weaker reason |
| [proofs/](proofs/) | full proofs of the statements that Parts 1 and 2 only sketch |

## In plain words

- **Counts of edges bound the degree.** A shape close to 1/6 must have almost all pairs of corners joined, about V²/6 edges in exactly three tetrahedra, and almost none in four or six.
- **Two attacks are the same problem.** For shapes with all edges present, "some corner can always be removed cheaply" and "almost all edges lie in exactly four tetrahedra" say the same thing.
- **Points placed one after another** outside the hull of the earlier ones give at most order n^(3/2) edge-disjoint triangles.
- **The share of n² cannot jump up and down.** If they reach a fixed share of n² for arbitrarily large n, they reach a smaller fixed share for every n (at least 6).
- **Shapes with an edge joined to every corner** can be described by a polygon in the plane whose corners carry heights that move at constant speed. The simplest pattern with many triangles fails there in its natural order.
- **What failed:** the third file is there so that nobody has to try these ideas again.

## Credit and literature

The question is Bihan's (arXiv 2610.29808 and 2611.34336). The order n^(3/2) for edge-disjoint faces, and the method of stripes behind many examples, are due to Nevo, Santos and Wilson (doi 10.1007/s00208-015-1232-x). Order n² triangles in 3-space without crossings are due to Pak (hexagon:2612.06757). That faces of one convex shape never overlap in a circle is Edelsbrunner's theorem (1990). The counting identities behind Part 1 (Σ_v w_v = 4d + A₁ and its relatives) are Hattori and Masuda's (*Theory of multi-fans*, 2003, arXiv math/0106229). All other quoted theorems are named in the parts.

Where a search was made, we found no earlier source; where none was made, the part says so. MathSciNet and Google Scholar were never searched, zbMATH and X not for these statements.

## Files

- `check_formulas.py`, `check_formulas.log` (Part 1), `check/` (Part 2): small programs written with this text.
- `proofs/`: the full proofs that Parts 1 and 2 only sketch, from eight working pages.
- `data/`: 17 edge-disjoint triangles on 11 corners and 19 on 12 (Part 2), the shapes of Part 1, section 8, with 24, 40, 60 and 80 corners.
- `code/corner-removal/`: programs and outputs for Part 1, section 7.
- Lean: [../lean-n4-all-shapes/](../lean-n4-all-shapes/README.md), folder `LeanShapes/` (Part 1, section 16 says what is covered). Checksums of these files: `LEAN-FILES.sha256` (check with `sha256sum -c LEAN-FILES.sha256` in this folder).
- Readers: [../reviews-addenda-50-55/](../reviews-addenda-50-55/README.md).
- `SHA256SUMS`.
