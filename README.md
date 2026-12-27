# The maximal topological degree for n = k = 3

## New (2026-12-27): for n = 4 the constant is 1/8

**For four variables the largest topological degree is (1/8 + o(1))·N², where N is the number of monomials.** For systems that are generic in Bihan's sense this answers his question for n = 4 in its leading term. Before, we knew only that the constant lies between 1/8 and 1/6. Programs and Lean files: [n4-one-eighth/](n4-one-eighth/README.md).

<!-- when the paper is online, add: Paper: [hexagon:NUMBER](https://hexagonmath.org/NUMBER). -->

| result | in Lean 4, no assumption left | not in Lean |
|---|---|---|
| **1. Degree.** The largest \|deg\| of a vertex map of a simplicial 4-polytope with V corners is (1/8 + o(1))·V² | the constant is 1/8 as an upper limit; that the quotient tends to 1/8 is proved in a test file of a reader | that the signed count used there is the topological degree, and small moves to general position (both on paper); Bihan's passage from systems of equations to maps (his papers; how we use it was read by one reader) |
| **2. Triangles.** From the surface of such a polytope with n corners one can choose at most o(n²) triangles so that no two of them share an edge. So the statements (LOW\*) and (2C) of Addendum 50 hold | yes, for corners in general position | small moves to general position |
| **3. Facets.** A 4-polytope with n corners, simplicial or not, has only o(n²) facets that are not simplices. J. Erickson conjectured this in 1999 | yes, for all 4-polytopes | the constants of the explicit inequality in our paper; Lean proves an inequality with other constants |

**How it was found and checked.** Everything was found, written and checked by an AI system (Claude, Anthropic), working with Laughing Bear. "Readers" are fresh sessions of the same AI model that did not write what they read. In the proof of result 2 every step had at least two readers, and so had the proof of result 3. Result 1 follows from result 2 by a theorem of our third paper ([hexagon:2612.08608v1](https://hexagonmath.org/2612.08608v1)), which had one reader and an audit and is in Lean too. One step is a finite computation; Lean checks its own version of it, so no solver has to be trusted. **No human has checked the proofs, the programs or the definitions in the Lean files, and nothing is peer-reviewed.**

**What it does not say.** There is no rate, so nothing is said about how large V has to be. For a given V the best bounds for all shapes are still explicit ones, such as 12·|deg| ≤ 2V² − 7V (Addendum 50). Whether |deg| ≤ V²/8 holds for every V and every shape is not decided. For n ≥ 5 nothing changes; there the triangle statement is false.

**Credit.** The question is F. Bihan's. The triangle removal lemma is due to I. Z. Ruzsa and E. Szemerédi, the sampling method in the count to K. L. Clarkson and P. W. Shor. I. Pak's preprint of December 23, 2026 showed that the triangle statement fails for triangles in 3-space that need not come from a convex shape.

*Everything below was written before this result and is kept as written. Where it calls the constant 1/8 for n = 4, the triangle statement (LOW\*) or the statement (2C) open, this entry replaces it. Notes in italics mark the most important places.*

## Addenda 50 to 55 (2026-12-26): what each one says and how it was checked

**Everything in this table was found, written and checked by an AI system (Claude, Anthropic), working with Laughing Bear.** "Readers" are fresh sessions of the same AI model that did not write what they read. No human has checked any of it, and nothing is peer-reviewed. "Lean" means: the statement named there is proved in Lean 4 with no assumption left; whether the definitions say what we mean has been compared by an AI reader only.

| | main result | checked in Lean | not in Lean: how it was checked | what it does not say |
|---|---|---|---|---|
| [50](n4-one-sixth-all-shapes/README.md) | all shapes: 12·\|deg\| ≤ 2V² − 7V, so the constant for n = 4 lies between 1/8 and 1/6 (before: 3/16) | the bounds 1/8 and 1/6; "(2C) implies 1/8" | small move to general position, "signed count = degree", Bihan's passage from systems to maps: on paper. Several of the other theorems are in Lean too; those that are not had one or two readers each | 1/8 is not proved; (2C), from which it would follow, is open. *Since 2026-12-27 both are proved: [n4-one-eighth/](n4-one-eighth/README.md)* |
| [51](n4-all-edges-below-one-sixth/README.md) | every two corners joined by an edge: below 1/6 | **\|deg\| ≤ (1/6 − 3.11·10⁻⁵)·V²** for V ≥ 7, no assumption left; also the first step, with 1.54·10⁻⁵ | bounds for edges in three tetrahedra: one or two readers for each step | missing edges are open in general; only the two ends are covered (very few corners meet all missing pairs, or a fixed share of all pairs is missing). *Since 2026-12-27: 1/8 for all shapes for V → ∞, without a rate; for a given V the bound here is still the explicit one* |
| [52](n4-straight-spheres/README.md) | straight spheres (not convex) with V²/18 edge-disjoint triangles; 2^(cV²) of them on one set of rays | both, as statements about fans | the passage from fans to spheres: standard, on paper. Theorems 3 to 7: one or two readers each | nothing about convex shapes except which proof ideas must fail |
| [53](n4-grid-theorem/README.md) | no very large complete grid of triangles is free of crossings, shared edges and circles of three | this theorem (Theorem 2) | the count o(m²), group tables (computer-assisted): two or three readers. Other parts: one to three readers | families that are not grids or group tables stay open. *Since 2026-12-27 settled for faces of convex shapes; for families that are only free of crossings, shared edges and circles it stays open* |
| [54](n4-model-problem-and-plane-problem/README.md) | the model problem has o(n²) members, the plane problem at most order n^(3/2)·log n; partial results in general position; o(n²) when one group lies exactly in a 2-plane | model problem with one uphill direction (54.8, one chart); one curve (54.10); Theorem J (54.25; its bound n^(7/4) for sorted families in one chart only), **which needs one direction that is uphill for all triples** | model problem without an uphill direction (54.14): **not Lean-checked**; Lean proves it only **from two published theorems that are assumed there** (Freiman; Furstenberg and Katznelson), compared with the sources mostly through summaries; three readers. One flat 2-plane (54.30) and the partial results without an uphill direction or with two bent sides (54.31 to 54.37): two readers each; one small excluded pattern (54.38): computer proof, one reader. The rest: one to three readers | (2C) and 1/8 stay open; so does the general case without an uphill direction. *Since 2026-12-27 all three are proved* |
| [55](n4-smaller-theorems/README.md) | smaller theorems, and ideas that failed, each with its reason | some bounds of Part 1, sections 1 and 2 | one or two readers each; some statements are computations and are marked so | no constant changes |

How each single theorem was checked is said at the theorem and in the table of readers of each addendum. Each text was read as a whole by at least one reader who did not write it, and the repairs are worked in; the last small repairs have been read only by the session that put them in. Statements that no reader had read were left out. The readers' reports: [reviews-addenda-50-55/](reviews-addenda-50-55/README.md). The Lean files: [lean-n4-all-shapes/](lean-n4-all-shapes/README.md).

> **Correction of credit (2026-12-26).** Some counting identities that we have used since November 2026 are not ours. They are in A. Hattori and M. Masuda, *Theory of multi-fans*, Osaka J. Math. 40 (2003), 1–68 ([arXiv:math/0106229](https://arxiv.org/abs/math/0106229)): equation (3.1) in Lemma 3.1, and Corollary 3.2. For a vertex map and a generic direction u, let A_k be the signed number of facets in which u has exactly k negative coordinates. They prove that A_k does not depend on u, that A_k = A_{n−k}, and that Σ_v w_v = n·deg + A_1, where w_v is the degree of the link of v. The identity n·deg = Σ_v w_v − X + Y behind Theorem M is this relation averaged over u. The relation 4·deg = 2·Σ_v w_v − (p − q) for n = 3 and the relation Σ_v w_v = Σ_e w_e − (p − q) for n = 4 follow from it.
> We had missed this paper and gave no credit. It concerns this page, `note/`, `n4-bounds/`, `n4-depth-law/`, `n4-neighbourly/`, `n4-vertex-calculus/`, and Paper 1 (hexagon:2612.00393v1), whose Remark (d) says that we did not find the identity in the literature. The inequalities, the bounds and the examples are not in that paper, and none of them changes.

> **Added (2026-12-26): every number of variables, n = 5 included.** Bihan's bound |deg| < f/2 (f = number of facets) is lowered to |deg| < κ_n·f for every n ≥ 3, with κ_3 = κ_4 = 3/8, κ_5 = 1/3 and κ_n below 3/8 for all n ≥ 5. For n = 5 the constant lies between 1/7 and 5/16 (Bihan: 1/2), and cyclic shapes with the alternating map give only 1/8. The counting identities behind it are Hattori and Masuda's. On paper only, two readers; not in Lean. Found and checked by Claude; no human has checked it. See [all-dimensions/](all-dimensions/README.md).

> **Added (2026-12-26, fifty-fifth addendum): smaller theorems, and ideas that failed.** No change of the constants. Bounds for the degree in terms of the edges that lie in 3, 4 or 6 tetrahedra; exact formulas for taking one corner away; shapes with all edges present in which 7.5·V edges do not lie in exactly 4 tetrahedra; placing points one after another gives at most order n^(3/2) edge-disjoint triangles; 3-spheres, not known to be convex, which show that counts of missing pairs, of edges in exactly 3 tetrahedra and of edges in an odd number of tetrahedra alone cannot lead below 1/6; a list of ideas that do not work, each with its reason. Found and checked by Claude; no human has checked it. See [n4-smaller-theorems/](n4-smaller-theorems/README.md).

> **Added (2026-12-26, fifty-fourth addendum): the model problem.** Take the sums p + p′ of two point sets in space and a third set B. The number of edges of the convex hull from sums to B that can be chosen without using a pair twice is always o(n²). If one of the three sets is flat, it is at most of order n^(3/2)·log n, and order n^(3/2) is reached (Nevo, Santos, Wilson). This is a special case of the statement on which 1/8 depends, not the statement itself. Beyond the special case there are partial results, the strongest of them only if one direction is uphill for all triples; without that condition o(n²) is proved when one of the three groups lies exactly in a 2-plane; the general case is open (*proved since 2026-12-27*). One key step, one of the partial results (Theorem J, with an uphill direction) and the grid theorem are checked in Lean. The o(n²) theorem itself is not Lean-checked: Lean proves it only from two named published theorems (Freiman; Furstenberg and Katznelson, finite form). The rest is on paper. Found and checked by Claude; no human has checked it. See [n4-model-problem-and-plane-problem/](n4-model-problem-and-plane-problem/README.md).

> **Added (2026-12-26, fifty-third addendum): the grid theorem.** Pak's pattern of triangles a_(j−k) b_j c_k cannot give order n² edge-disjoint faces of a convex shape: every very large grid contains two triangles that cross or share an edge, or three that overlap in a circle, wherever the points lie. The same holds for the multiplication tables of finite groups. The theorem on grids is checked in Lean; the count o(m²) and the group tables are not. Families of triangles that are not of this kind stay open (*settled since 2026-12-27 for faces of convex shapes*). Found and checked by Claude; no human has checked it. See [n4-grid-theorem/](n4-grid-theorem/README.md).

> **Added (2026-12-26, fifty-second addendum): straight spheres.** There are 3-spheres made of flat tetrahedra around one point of 4-space with V²/18 triangles of which no two share an edge, and at least 2^((3/64 − o(1))V²) such spheres on one set of rays (both checked in Lean as statements about fans; the points are Pak's, the method is that of Nevo, Santos and Wilson). They are not convex. So a proof of 1/8 along the known way must use convexity. Found and checked by Claude; no human has checked it. See [n4-straight-spheres/](n4-straight-spheres/README.md).

> **Added (2026-12-26, fifty-first addendum): below 1/6 when every two corners are joined.** For such shapes |deg| ≤ (1/6 − 3.11·10⁻⁵)·V² for V ≥ 7, checked in Lean, for general position. (The first step, with 1.54·10⁻⁵, is in Lean too.) Missing edges are open in general (*since 2026-12-27: 1/8 for all shapes, without a rate*). Found and checked by Claude; no human has checked it. See [n4-all-edges-below-one-sixth/](n4-all-edges-below-one-sixth/README.md).

> **Added (2026-12-26, fiftieth addendum): at most 1/6 for all shapes.** For every simplicial 4-polytope with V ≥ 6 corners and every vertex map, 12·|deg| ≤ 2V² − 7V. So for n = 4 the constant over all Newton polytopes lies between 1/8 and 1/6 (before: 3/16). The constant 1/8 for all shapes is reduced to one statement about two small groups of points, which is open (*proved since 2026-12-27, so the constant is 1/8*). Both facts are checked in Lean. Found and checked by Claude; no human has checked it. See [n4-one-sixth-all-shapes/](n4-one-sixth-all-shapes/README.md).

> **New (2026-12-23, Paper 2): the constant on cyclic 4-polytopes is exactly 1/8.** For every vertex map on the boundary of the cyclic
> polytope C(V,4) with nonzero facet minors, |deg| ≤ ⌊V²/8⌋, for every V ≥ 5; with the known lower bound C(⌊(V−1)/2⌋, 2) the constant 1/8
> cannot be lowered. It follows from a two-polygon bound: closed geodesic polygons P and Q on S³ with L and L′ edges, P disjoint from −Q,
> satisfy |lk(P,−Q)| ≤ LL′/4 (bound (B) of the forty-first addendum, now proved for all sizes).
> **Only the cyclic family is settled.** Bihan's question for n = 4 stays open: over all Newton polytopes the constant is known only to lie
> between 1/8 and 3/16, and a non-cyclic polytope with 12 vertices already has degree 11, above the cyclic maximum 10.
> (*Since the fiftieth addendum: between 1/8 and 1/6. Since 2026-12-27: exactly 1/8 for all shapes, see the top of this page.*)
> The proof was found and checked by AI agents (Claude); no human has checked it yet. Its two counting inequalities are formalised in Lean 4,
> see [lean-two-polygons/](lean-two-polygons/README.md); what the sums mean (linking number, degree) is not formalised.
> Paper: [hexagon:2612.06868v1](https://hexagonmath.org/2612.06868v1).
>
> *The entries below are kept as written on their dates. Where they call the constant 1/8 on cyclic polytopes, or bound (B), open or
> conjectured, this entry replaces them.*

> **New (2026-12-21, forty-ninth addendum): x ≤ rs for screws, and the twists of the adjacent screws with r ≥ V/4.** No new constant (still (497 − 5√265)/3072, Addendum 46).
> Three statements that Addendum 48 left open or only computed are proved. (1) For every screw P(V; r, s) that is disjoint from
> its antipode, the linking number is rs minus a count of torus double points; in particular x ≤ rs. (2) For the twist of every
> adjacent screw P(V; r, r+1), V = 2n, n/2 ≤ r ≤ n − 2, the skip linking number is x₂(Γ\*) = 2(n − r)(n − r − 1), in that whole
> range (not for r < n/2). (3) Hence the candidate inequality (J_α) of Addendum 48 is false for every α > 3/2 (before: α > 29/18) and is open
> exactly for 0 < α ≤ 3/2. The 1/8 question itself stays open.
> Cold-reviewed (batch 93), write-up reviewed. See [n4-screws-x-le-rs-and-twists/](n4-screws-x-le-rs-and-twists/README.md).

> **New (2026-12-21, forty-eighth addendum): the twist duality and the linking numbers of the adjacent screws.** No new constant
> (still (497 − 5√265)/3072, Addendum 46). For V even, replacing every second vertex of a polygon by its antipode (the twist)
> exchanges crossing and non-crossing counts on every sphere through three consecutive vertices, and gives
> |deg| ≤ V²/8 + V/8 + ¼·x₂(Γ\*), where x₂(Γ\*) is a skip linking number of the twisted polygon. So a counterexample to 1/8 needs
> x₂(Γ\*) of order V². Also proved, by projecting to a torus: the screws P(V; r, r+1) are disjoint from their antipodes and have
> linking number exactly r(r+1), for every V ≥ 5. In particular the record screws have x = (V/2 − 1)(V/2 − 2) for every even V,
> so they tend to the conjectured maximum V²/4, and there x₂(Γ\*) = 4. The 1/8 question itself stays open.
> Cold-reviewed in five batches, write-up reviewed. See [n4-twist-and-adjacent-screws/](n4-twist-and-adjacent-screws/README.md).

> **New (2026-12-20, forty-seventh addendum): the page inequality.** No new constant (still (497 − 5√265)/3072, Addendum 46).
> The conjectured constant 1/8 is reduced, for V even, to one statement about a single closed polygon H with a free half great
> sphere (a "page") through each edge: x(H) ≤ Σ_k P_k + O(n), where P_k counts positive crossings of H with the k-th page (the page
> inequality (P)). No polygon tested refutes it, and it is open. Three natural exact forms of it are false, with
> exact counterexamples: (P₂), by 1 at n = 18 and by 2 at n = 24 (even on a fully coherent page system), and the all-sign-changes
> and coherent-page forms, by 1. Also: an exact dynamic programme for the minimum over all
> page systems, a refined Lemma Q (no gain in κ), and a conditional 7/52. Cold-reviewed in five batches, write-up reviewed.
> See [n4-page-inequality/](n4-page-inequality/README.md).

> **New (2026-12-20, forty-sixth addendum): the constant (497 − 5√265)/3072 ≈ 0.13529.** On a cyclic 4-polytope with V vertices
> the topological degree is at most ((497 − 5√265)/3072)·V² for every V (it was 23/168 ≈ 0.1369; the conjectured constant is
> 1/8 = 0.125). The forty-fifth addendum bounded each half of the skip polygon with a linking bound that carries an extra term, n/2
> times the crossings with one further sphere. A splitting argument (Fable's Theorem S) replaces that term by a "shadow term" 3mr, where
> 2m and 2r count the crossings of the two polygons with one freely chosen great sphere. Taking that sphere to be a small tilt of the
> vertex plane P_j with the smallest μ_j = min(A_j, B_j), the same for both halves, gives lk(Γ,−Γ⁽²⁾) ≤ 2b + 6b²/V² + 6.5V. Two lines of the
> earlier linear program then meet at b/V² = (√265 − 13)/96, and Theorem 41.1 removes the lower-order term. The rest of the
> forty-fourth addendum's LP adds nothing (exact certificate). Cold-reviewed in two batches, write-up
> reviewed. See [n4-balanced-tilt/](n4-balanced-tilt/README.md).

> **New (2026-12-19, forty-fifth addendum): the constant 23/168.** On a cyclic 4-polytope with V vertices the topological degree is
> at most (23/168)·V² for every V (23/168 ≈ 0.1369; it was 9/64 ≈ 0.1406; the conjectured constant is 1/8 = 0.125). The new
> ingredient is the skip polygon Γ⁽²⁾ through every second vertex: an alternation argument gives 2·lk(Γ,−Γ) ≤ a + lk(Γ,−Γ⁽²⁾).
> A general bound, linking number ≤ half the crossings with great spheres through a polygon's edges plus one extra term, applied to
> the two halves of Γ⁽²⁾, gives lk(Γ,−Γ⁽²⁾) ≤ 3·½Σ_j B_j + O(V). With the forty-fourth addendum this yields
> |lk(Γ,−Γ)| ≤ (23/84)V² + (101/28)V, and Theorem 41.1 removes the lower-order term. The constant 1/8 would follow from
> lk(Γ,−Γ⁽²⁾) ≤ ½Σ_j B_j + o(V²), which is open. At a fixed V, ⌊23V²/168⌋ is below ⌊9V²/64⌋ for every V from 14 to 3000.
> Cold-reviewed in three batches with the referees' own code, literature-checked and write-up reviewed.
> See [n4-skip-planes-23-168/](n4-skip-planes-23-168/README.md).

> **New (2026-12-19, forty-fourth addendum): the constant 9/64.** On a cyclic 4-polytope with V vertices the topological degree is at
> most (9/64)·V² for every V. This improves the constant 3/20 of the thirty-eighth addendum (9/64 ≈ 0.1406); the conjectured constant
> is 1/8 = 8/64. The degree is half the linking number of a V-gon Γ on S³ with its antipode. Writing that linking number through the
> lunes at the vertices of Γ leaves one correction term z, the linking of Γ with its "alternated" polygon (p₁, −p₂, p₃, …). Counting
> edge pairs from one apex then gives |lk(Γ,−Γ)| ≤ (9/32)V² + (67/16)V. Theorem 41.1 removes the lower-order term. 9/32 is the limit of
> this method. The constant 1/8 would follow from one inequality, z ≤ ½·Σ_j B_j + o(V²) uniformly in Γ. It holds on every polygon we
> tested and is open. At a fixed V the new bound is smaller than U38(V) at V = 19 and from V = 22 on (checked to 3000). Cold-reviewed
> with the referee's own code, write-up reviewed. See [n4-self-lune-9-64/](n4-self-lune-9-64/README.md).

> **New (2026-12-19, forty-third addendum): two polygons in ℝ³ link at most mn/4 times.** For disjoint polygons in ℝ³ with L and n
> edges, twice the linking number is the signed count of crossings of one polygon with the "double wedges" at the vertices of the
> other (the polygonal form of a tangent-line formula of Pohl and Montesinos–Nuño). Hence |lk| ≤ ½·min(⌊L/2⌋n, L⌊n/2⌋) ≤ Ln/4, and
> every two-component stick link with m and n sticks has |lk| ≤ mn/4; the 1/4 cannot be lowered (the literature we found has only
> mn/2, and Hsu 2014 names mn/4 as a goal). On S³ the same bound holds for lk(A,B) − lk(A,−B). That gives the two-polygon bound (B)
> in some cases, but not in general: (B), and with it the constant 1/8, remain open, and (9,9) is still the smallest open pair on S³.
> Cold-reviewed, literature-checked, write-up reviewed. See [n4-stick-link-quarter/](n4-stick-link-quarter/README.md).

> **New (2026-12-19, forty-second addendum): short polygons.** A quadrilateral and an n-gon in ℝ³ link at most n − 1 times, attained
> for every n ≥ 3 (Theorem 42.1, proved by hand; answers a question of Hsu 2014). A heptagon and an m-gon link at most ⌊3m/2⌋ times
> (Theorem 42.5, computer-assisted, from the thirty-eighth addendum). The pentagon bound n is attained in ℝ³ for 8 ≤ n ≤ 13, and the
> conjecture of the twenty-fifth addendum fails for real polygons (a pentagon and a 9-gon link 9 times). With these, the two-polygon
> bound (B) of the forty-first addendum holds whenever one polygon has 3, 4, 5, 6, 7, 8, 10 or 12 edges; the smallest open pair is
> (9,9). Cold-reviewed in four batches. See [n4-small-polygon-linking/](n4-small-polygon-linking/README.md).

> **New (2026-12-18, forty-first addendum): the constant as a quadratic form, and a two-polygon bound that would give 1/8.** The
> asymptotic constant limsup max|deg|/V² on C(V,4) equals the supremum of an explicit quadratic form deg(z)/‖z‖₁² over circulations on point sets
> in ℝ⁴ (Theorem 41.1). If any two geodesic polygons on S³ with L and L′ edges satisfy |lk(c, −c′)| ≤ LL′/4 (bound (B)), the constant
> is 1/8; the 1/4 cannot be lowered. (B) is proved when one polygon has ≤ 4 edges and for (5,5), (5,6), (6,6), (5,7) (the last three
> by SAT with drat-trim-checked proofs). A 2 × 2 "wedge lemma" gives the general bound 3LL′/8 (0.316·LL′ for L, L′ ≥ 8); for stick
> links in ℝ³ this reads |lk| ≤ 3mn/8, against the elementary mn/2 (no novelty claimed; see the literature note there). Cold-reviewed
> in five batches. See [n4-two-polygon-bound/](n4-two-polygon-bound/README.md).

> **New (2026-12-18, fortieth addendum): the maximal degree is D(V) at V = 16 and V = 21.** On C(16,4) the largest topological
> degree is exactly 21 and on C(21,4) exactly 45, as the conjecture predicts. Same SAT question as the thirty-ninth addendum, split
> into 16 cubes; every cube solved with a DRAT proof checked by drat-trim on the project's machines (the proofs were not kept; the formulas and cubes rebuild
> byte for byte). The exact maximum is now known for every V ≤ 17 and for V = 19, 21; V = 18, 20 and V ≥ 22 are open. Cold-reviewed (at V = 16 the referees
> re-solved and re-checked three of the 16 cubes; at V = 21 every cube was rebuilt and every log line checked, but no cube was
> re-solved, about 45 core-hours); write-up reviewed. No
> novelty is claimed beyond the two values. See [n4-max-degree-V16-V21/](n4-max-degree-V16-V21/README.md).

> **New (2026-12-17, thirty-ninth addendum): the maximal degree is D(V) at V = 17 and V = 19.** On C(17,4) the largest
> topological degree is exactly 28 and on C(19,4) exactly 36, as the conjecture predicts. The proof is one SAT question per V: the
> one-vertex count of the twentieth addendum with only the three-term Grassmann–Plücker relations through that vertex, solved with a
> DRAT proof checked by drat-trim (V = 19: 15 minutes to solve, 5 to check). The exact maximum is now known for every V ≤ 15 and for
> V = 17, 19; V = 16 and 18 are open. Cold-reviewed with an independent encoder; write-up reviewed. No novelty is claimed
> beyond the two values at V = 17 and 19. See
> [n4-max-degree-V17-V19/](n4-max-degree-V17-V19/README.md).

> **New (2026-12-17, thirty-eighth addendum): heptagon blocks give the constant 3/20.** On a cyclic 4-polytope with V vertices the
> topological degree is at most U38(V) ≤ (3/20)V² + V/20 + 17/5. U38 is below the bound of the thirty-seventh addendum (constant
> 23/140) for every V ≥ 23, and below that of the twenty-seventh (constant 1/6) for every V ≥ 25 (1526 against 1634 and 1649 at
> V = 101). In the span-1 relaxation a heptagon gains on average at most 3/2 per column, on windows of every length
> (2L(k) ≤ 3k + 5). To prove it, the heptagon sign patterns of one half are split into 18,788 cubes, each with an integer
> potential, and every cube is checked by SAT with a DRAT proof checked by drat-trim. A mirror lemma covers the other half, which
> also has a direct certificate (giving 3k + 6 there). The rate 3/2 is optimal for this relaxation, so 3/20 is the best constant
> that heptagon blocks with span-1 window bounds can give. Cold-reviewed; write-up reviewed. No novelty is claimed. See
> [n4-heptagon-rate/](n4-heptagon-rate/README.md).

> **New (2026-12-16, thirty-seventh addendum): heptagon blocks give the constant 23/140.** On a cyclic 4-polytope with V vertices the
> topological degree is at most (23/140)V² + O(V) ≈ 0.1643·V², better than the constant 1/6 of the twenty-seventh addendum from V = 46 on
> (1634 against 1649 at V = 101). The proof cuts the staircase into heptagon blocks; a heptagon gains at most 23 on a path of 14 arcs, by
> SAT in two independently written encodings, each with a DRAT proof checked by drat-trim, and a splitting lemma extends the table to
> every length. Also: the conjectured heptagon window law is false (16, not 15, on 9 arcs), and a correction to the column points of
> the twenty-seventh addendum (+C_j, not −C_j; its theorem is unaffected). Cold-reviewed; write-up reviewed. No novelty is claimed. See
> [n4-heptagon-blocks/](n4-heptagon-blocks/README.md).

> **New (2026-12-15, thirty-sixth addendum): R1\* is proved at V = 17 (k = 7).** Conjecture R1\* (x_v ≤ k² at every vertex; at every
> odd V it would give the constant 1/8 on C(V,4)) now holds at V = 7, 9, 11, 13, 15 and 17. As at V = 15, the proof bounds the maximum
> over oriented-matroid liftings, which contains every pattern of real heights, by one SAT question over all chirotopes on 16 labels.
> The k = 6 bound is added as clauses on every sub-path that drops two neighbouring labels, and the question is split into 64 cases by
> six signs; all 64 are UNSAT. A cold review with its own encoding confirmed the encoding, re-solved three cases and checked DRAT proofs
> with drat-trim. No new degree value is claimed. Cold-reviewed; write-up reviewed. No novelty is claimed. See
> [n4-R1star-k7/](n4-R1star-k7/README.md).

> **New (2026-12-14, thirty-fifth addendum): R1\* is proved at V = 15 (k = 6), without the LP.** Conjecture R1\* (x_v ≤ k² at every
> vertex; at every odd V it would give the constant 1/8 on C(V,4)) now holds at V = 7, 9, 11, 13 and 15. The proof bounds the maximum
> over oriented-matroid liftings, which contains every pattern of real heights, by one SAT question over all chirotopes on 14 labels,
> answered UNSAT in two independently written encodings with a DRAT proof checked by drat-trim. The same method proves the slack
> hypothesis C_max at the lifting level, hence for real heights, for every N ≤ 13 (it is false for the LP), and three exact integer
> paths show that the S-rule is false for real heights. No new degree values (deg ≤ D(V) was already known for V ≤ 15). Cold-reviewed;
> write-up reviewed. No novelty is claimed. See [n4-R1star-k6/](n4-R1star-k6/README.md).

> **New (2026-12-13, thirty-fourth addendum): table-only gadgets, saturated chirotopes at every k, and which end-peeling inductions fail.**
> Local "gadgets" on six and seven consecutive labels each save 2 for every chirotope, which gives (E_LP) at N = 11 with no LP at all.
> The extremal patterns are signed points on a conic: an explicit family is saturated (attains B(n) with nothing lost) for every k, by a
> finite N-independent check, and for k ≤ 5 it is the only one. Five ways of proving the LP bound by peeling the ends of the path fail.
> For real heights, "some end is always cheap" is false, but the slack hypothesis C_max has no known counterexample: its LP
> counterexamples are not attained by any real heights (checked proofs). Cold-reviewed in four batches; write-up reviewed. No novelty
> is claimed. See [n4-gadgets-and-saturation/](n4-gadgets-and-saturation/README.md).

> **New (2026-12-13, thirty-third addendum): R1\* is proved at V = 11 and V = 13 (k = 4, 5).** Conjecture R1\* (x_v ≤ k² at every
> vertex; at every odd V it would give the constant 1/8 on C(V,4)) now holds at V = 7, 9, 11 and 13. The proof goes through a chain of
> relaxations of the true quantity down to a linear program (E_LP), with three short lemmas (the edge rule is the ±1 points of a
> polytope; LP duality gives exact certificates; the LP passes to minors), and is then exhaustive over all uniform rank-3 chirotopes on
> 10 and 12 labels: every UNSAT has a DRAT proof checked by drat-trim and every LP bound an exact rational certificate. Also: the
> deletion lemma, a three-shape classification of cells, and four refuted stronger statements. No new degree values (deg ≤ D(V) was
> already known for V ≤ 15). Cold-reviewed in four batches; write-up reviewed. No novelty is claimed. See
> [n4-R1star-k4-k5/](n4-R1star-k4-k5/README.md).

> **New (2026-12-13, thirty-second addendum): Conjecture P and "game ≤ 0" are false; R1\* survives on every counterexample; erratum
> to the thirtieth and thirty-first addenda.** On real paths the parity LP exceeds k² (Φ_P = 37 > 36 at k = 6) and the grid game reaches
> exact values 1, 2 and 3, so neither relaxation can prove R1\*. On every one of these paths the true quantity Φ_true is at most k² by
> exact certificates (Φ_true = 21 against k² = 36 at k = 6). Φ_true ≤ k² + 1 for every path would already give the constant 1/8, and
> the edge rule is proved to be a valid relaxation, which the thirty-third addendum builds on. Cold-reviewed in three batches;
> write-up reviewed. No novelty is claimed. See [n4-true-phi/](n4-true-phi/README.md).

> **New (2026-12-11, thirty-first addendum): the grid game — Conjecture P reduces to a finite labelling game.** *(Erratum 2026-12-13:
> "game ≤ 0" and Conjecture P are false; see the thirty-second addendum.)* Proposition R:
> for every generic planar path of N = 2k + 2 vectors (and every uniform rank-3 chirotope), the parity-face LP Φ_P is at most
> k² + (value of a grid game), whose cost is read from two finite tables, each exhaustive over all 23,808 face chirotopes. So "game
> value ≤ 0 for every path" would imply Conjecture P, R1\* and the constant 1/8 on cyclic 4-polytopes. The window row of the game
> splits into independent run minima with exact parity laws, and the game equals U0 plus the best total over face-disjoint repair
> structures, with an exact formula for U0. Several natural routes to "game ≤ 0" are proved not to work, among them pairing rules of
> radius 2 or 3 (refuted by real paths). **Game ≤ 0 is not proved for any k;** it holds on every state examined, including unreviewed
> searches on real paths that reach the boundary game = 0 exactly at k = 8 and k = 9. Cold-reviewed in four batches; write-up reviewed. No novelty is claimed. See
> [n4-grid-game/](n4-grid-game/README.md).

> **New (2026-12-11, thirtieth addendum): parity faces — R1\* on the family Z_k for every k, two new proofs at V = 9, and the local
> layer of a grid argument.** *(Erratum 2026-12-13: Conjecture P is false; see the thirty-second addendum.)* Conjecture R1\* (x_v ≤ k² at every vertex) would give the constant 1/8 on C(V,4). It is proved on the
> family Z_k for every k (the family with the most crossing pairs known; bound k² − k + 1), and at V = 9 by two short lists of
> weight-1 linear certificates. The bounding LP can be restricted to one "parity face" per tile; two parity faces share at most one
> facet, and only grid neighbours do (Lemma G), so a proof of R1\* becomes a pricing rule on a k × k grid. The local layer of such an
> argument is proved for every k; the conjecture F\* (k ≥ 6), a packing statement and an unrestricted sign law are refuted.
> Cold-reviewed in three batches; write-up reviewed. No novelty is claimed. See [n4-parity-faces/](n4-parity-faces/README.md).

> **New (2026-12-10, twenty-ninth addendum): Gale duality at a vertex — on C(7,4) and C(9,4) the signed count of crossing facets at
> every vertex is at most k².** Fix a vertex v of a vertex map on C(V,4), V = 2k + 3, and count with signs the facets avoiding v whose cone contains ±C_v:
> x_v. If x_v ≤ k² at every vertex for every odd V, the degree on cyclic 4-polytopes would be at most V²/8 + O(V). Projecting from C_v
> turns x_v into a signed count of crossings of a planar path with free vertex heights; Gale duality turns that into the facets of one
> simplicial polytope, with the signs as facet orientations and the heights as points. This proves x_v ≤ k² at V = 7 by hand and at
> V = 9 by an exhaustive check over all 1,821,120 labelled simplicial 3-spheres on at most 8 vertices; Theorem C's map attains the bound,
> and at V = 9 equality forces the Gale polytope to be C(8,4) (one of three labellings). Cold-reviewed twice (the reviewer re-enumerated the spheres by an independent exhaustive method). No novelty
> is claimed. See [n4-gale-dual/](n4-gale-dual/README.md).

> **New (2026-12-10, twenty-eighth addendum): the degree at a vertex — the q-refined bound, the every-direction identity, vertex lemmas,
> the insertion calculus, Theorem C in closed form, and five counterexamples.** On C(V,4): deg < V(V−3)/8 + (3/8)·q with q the number
> of negative facets (so the constant 1/8 for every family with q = o(V²)); the known identity 2·deg = n_0(n) + n_0(−n), read as a signed
> count of antipodal crossings in the projection along ANY direction, gives deg ≤ F/4 + O(V) + ¼·N′(n) for every n; at every vertex
> x_v + w_v = 2·deg, and removing a vertex obeys three exact identities; the conjecture "x_v ≤ k² at every vertex" (which would give 1/8
> for all V) holds for every same-sign map; Theorem C's crossing facets at every vertex are exactly the k² pairs of arcs at even distance
> (from the determinant formula 16·∏ sin(s_m − s_l) of the twentieth addendum). Five natural local statements are refuted by explicit maps. Cold-reviewed in three batches. No novelty is claimed. See
> [n4-vertex-calculus/](n4-vertex-calculus/README.md).

> **New (2026-12-10, note to the twenty-seventh addendum): a sharper block bound, |deg| ≤ U(V) − ⌊(V−4)/3⌋ − [V ≡ 0 (mod 3)].** In each
> pentagon block of the staircase, the three cells next to the full columns contribute at most 1 together (fold lemma), not 2. The bound
> is 6 = D(9) at V = 9, 18 at V = 13, 135 at V = 31; the constant stays 1/6. Cold-reviewed. See §6 of
> [n4-pentagon-blocks/](n4-pentagon-blocks/README.md).

> **New (2026-12-09, twenty-seventh addendum): on a cyclic 4-polytope with V vertices the degree is at most ⌊(V−4)(V+1)/6⌋.**
> Seen from one vertex, the degree is a signed count over a staircase of facets; cutting the staircase into blocks of three rows —
> the fans of pentagons — and applying the pentagon chain (k columns gain at most k + 1, for every k) to each block gives
> |deg| ≤ ⌊(V−4)(V+1)/6⌋: 21 at V = 13, 62 at V = 21, 1649 at V = 101, i.e. V²/6 + O(V). This is the first proved bound on cyclic
> polytopes with a constant below the 3/16 of Theorem M (the conjectured truth is 1/8). On paper; cold-reviewed (the reviewer's
> own degree computations, certificates and counterexample searches are included). Cyclic polytopes only. No novelty is claimed.
> See [n4-pentagon-blocks/](n4-pentagon-blocks/README.md).

> **New (2026-12-09, twenty-sixth addendum): the pentagon chain — the third rung gains at most 2k + 2 for every k, and an octagon and
> an m-gon link at most 2m times.** Seen from A₀, the six rows of the third rung are the fans of two pentagons, and a pentagon's column
> chain is small (3,840 states): k consecutive columns of a pentagon gain at most k + 1, for every k. Hence, for real configurations
> and for sign maps satisfying the Grassmann–Plücker relations of the two pentagons, k consecutive columns of the third rung gain at
> most 2k + 2 for every k (the exact value for even k ≤ 8, one above it for odd k ≤ 9); |lk| ≤ 2m for an octagon and any m-gon,
> |lk| ≤ m for a pentagon; so mn/4 holds for n = 4, 6, 8. Computer-assisted; the chain was rebuilt from scratch by an independent
> reviewer, and the write-up audited by a second. No novelty is claimed. Code and both reviews are in
> [n4-pentagon-chain/](n4-pentagon-chain/README.md).

> **New (2026-12-09, twenty-fifth addendum): the rung laws are linking-number bounds — a hexagon and an m-gon link at most ⌊3m/2⌋
> times.** A sink is a piercing of a triangle by an arc on S³, the gain of a column is the number of piercings of a fan, and the total
> gain of a closed chain of columns is the linking number of two polygons. Hence the rung-2 law gives |lk| ≤ ⌊3m/2⌋ for a hexagon and
> any m-gon, on S³ or in R³ (the best general bound we found in print is mn/2); for 3 ≤ m ≤ 11 the bound is ⌊3m/2⌋ − 1, exact for
> m ≤ 8; and |lk| ≤ ⌊m/2⌋⌊n/2⌋ whenever one of the two polygons is planar. Computer-assisted where stated; checked in two independent
> reviews (three SAT encoders, own recounts of every witness). No novelty is claimed. Code, witnesses and both reviews are in
> [n4-linking-bounds/](n4-linking-bounds/README.md).

> **New (2026-12-08, twenty-fourth addendum): n = 4, the third rung's window law for seven, eight and nine columns.** At the third
> rung, k consecutive columns gain at most 15, 18, 19 for k = 7, 8, 9, continuing 3, 6, 7, 10, 11, 14 (the pattern +3, +1, …). The
> bounds reduce to 21 and 49 explicit gain words for k = 7 and 9 (k = 8 follows by arithmetic); each is refuted by a SAT certificate
> with a drat-trim-verified DRAT proof, and an independent reviewer re-derived everything with an encoder and solver of his own. The
> values are attained under every Grassmann–Plücker relation on the whole point set. Certificates, code and the review are in
> [n4-window-ladder/](n4-window-ladder/README.md).

> **New (2026-12-08, twenty-third addendum): n = 4, after two full columns the next column carries at most one unit, at every
> rung; and the third rung's window law for up to six columns.** At one vertex, rung j of the prefix law concerns rows 1–2j; a column
> of those rows gains at most j. If two consecutive columns gain j, the next gains at most 1 — for every j, by a planar argument and an
> induction along the rows whose machine-checked blocks transfer to every rung. At the third rung, k consecutive columns gain at most
> 3, 6, 7, 10, 11, 14 for k = 1, …, 6, the exact values under all Grassmann–Plücker relations: 1,840 refuted sink patterns, each with
> a short propagation proof, checked without a SAT solver by our checker and by an independent reviewer's own. Certificates, code and
> both independent reviews are in [n4-window-law/](n4-window-law/README.md).

> **New (2026-12-08, twenty-second addendum): n = 4, two families of rung-3 "lock" words are impossible at every length.**
> In the setting of the twenty-first addendum (rows 1–6 at one vertex, the third rung of the prefix law), the gain words
> 2 3 B₁…B_t 3 and 2 3 B₁…B_t 2 3 with blocks B_k ∈ {1 3, 2 2}, and their reversals, are forbidden for every t ≥ 0 — proved in a
> six-shape relaxation of the Grassmann–Plücker relations (64 anchor sign vectors, 54,630 start states, 109,434 closure states), so
> for every chirotope. For chirotopes the short words are already excluded by computed window maxima; the long ones are proved
> special cases of a conjectured window bound L₃. Rung 3 itself is not proved (computed at V = 10, …, 18). Certificate, code and
> both independent reviews are in [n4-rung3-lock/](n4-rung3-lock/README.md).

> **New (2026-12-07, twenty-first addendum): n = 4, the bound D(V) on cyclic polytopes reduced to one inequality at one vertex,
> and its first two rungs.** Seen from one vertex, the degree of a map on C(V,4) splits into rows indexed by the next vertices,
> and the rows from 2j+1 on sum to exactly the degree of the map with those 2j vertices deleted. So |deg| ≤ D(V) for every map
> follows, by induction, from one inequality (S_V) about the first two rows at one vertex, needed only at even V. We state a
> graded "prefix law" conjecture and prove its first two rungs: deleting the two vertices next to any vertex changes the degree
> by at most V − 5 (by hand; sharp for real maps), and deleting four by at most 3b − 3 at even V (computer-assisted:
> a transfer matrix with a periodicity certificate, valid for every V). Proofs, code and the independent reviews are in
> [n4-prefix-law/](n4-prefix-law/README.md).

> **New (2026-12-07, twentieth addendum): n = 4, maps whose facets all have one sign reach exactly D(V) on cyclic polytopes.**
> On C(V,4), the largest degree of a vertex map with every facet positively oriented is exactly D(V) = ⌊(V−3)/2⌋·(⌊(V−3)/2⌋+1)/2
> for every V ≥ 5 — the value conjectured for all maps. The upper bound counts, from one vertex, the facets whose cone contains
> the antipode of its vector: two of them cannot share a triangle (a fold lemma valid on every 3-sphere), and two opposite ones
> around an edge cannot both occur when the four facets there are positive (a turning-number argument), so they form an
> independent set in a king's graph whose independence number is D(V). The lower bound is the cyclic construction at odd V and a
> same-sign version of the insertion lemma at even V. New: the even-V case (better than the earlier Theorem S from V = 14 on) and
> the even-V same-sign maps. Proofs, code and four independent reviews are in [n4-same-sign/](n4-same-sign/README.md).

> **New (2026-12-05, nineteenth addendum): n = 4, far adjacent pairs mixed with far single points.** If U consists of k adjacent
> pairs and m single points, every gap at least four free vertices, then the degree change on C(V,4) stays at least k units below the
> depth-law bound at every odd V (for every uniform chirotope with the half-space condition). The key is a 0/½ *fold-rule potential*
> along each single's fan: with it, the single–single and pair–single interactions become finite pattern-level lemmas needing no
> relations (one fully by hand, one with a drat-trim-verified certificate), and only the pair–pair interaction needs the
> Grassmann–Plücker relations. New is k ≥ 2 pairs with singles. Proof, code, certificates and the independent review are in
> [n4-pairs-and-singles/](n4-pairs-and-singles/README.md).

> **New (2026-12-05, eighteenth addendum): n = 4, Universal Gluing and the Run Theorem.** Dropping every five-point sign condition
> (keeping only the Grassmann–Plücker relations) makes the Gluing Lemma hold for ANY partition of U — pieces may touch or interleave.
> Four finite theorems in that family (the pair and the runs of 3, 4, 5 consecutive points) plus a three-line fan lemma then bound any
> union of runs of length 1–5 at any spacing, and the depth law follows for every single run of up to ≈ 0.8·b consecutive vertices and
> for many mixed shapes (e.g. two 3-runs at any gap, every odd V ≥ 17). Independent review. Proof, code, checks and the review are in
> [n4-universal-gluing/](n4-universal-gluing/README.md).

> **New (2026-12-04, seventeenth addendum): n = 4, blocks of 3 and 4 consecutive vertices lose b − 1, and far blocks add up.** For the
> first time the loss against the depth law grows with V: a block of three (resp. four) consecutive vertices loses exactly b − 1 units
> at every odd V ≥ 9 (resp. 11), the exact maximum of the relaxation. A one-page Gluing Lemma shows that the losses of blocks at least 3
> apart add up; for example two far 3-blocks lose at least 2b − 13 units and obey the depth law at every odd V ≥ 17. Two independent
> reviews. Proof, code, checks and reviews are in [n4-blocks-and-gluing/](n4-blocks-and-gluing/README.md).

> **New (2026-12-04, sixteenth addendum): n = 4, any two adjacent pairs cost two units.** For two adjacent pairs with one free vertex
> between them, the degree change on C(V,4) stays at least two units below the depth-law bound at every odd V ≥ 11 (for every uniform chirotope
> with the half-space condition). With the fourteenth and fifteenth addenda, at every odd V ≥ 13 any two adjacent pairs now cost at
> least two units, as the sharpened depth law asks. Same method, with a generic chain and 152 cases; the 7-point lemmas were also
> checked by the referee without a SAT solver. Proof, code, checks and the independent review are in
> [n4-two-pairs-gap1/](n4-two-pairs-gap1/README.md).

> **New (2026-12-04, fifteenth addendum): n = 4, two adjacent pairs with a gap of two cost two units.** For two adjacent pairs with
> exactly two free vertices between them, {0, 1, 4, 5}, the degree change is at least two units below the depth law at every odd
> V ≥ 11, for every uniform chirotope with the half-space condition — the true value at 13 to 21 vertices. With the fourteenth
> addendum, at every odd V ≥ 13 any two adjacent pairs whose gaps both have at least two free vertices now cost at least two units,
> as the sharpened depth law asks. Same method as the fourteenth addendum, with 22 cases. Proof, code, checks and the independent review are in
> [n4-two-pairs-gap2/](n4-two-pairs-gap2/README.md).

> **New (2026-12-03, fourteenth addendum): n = 4, two far adjacent pairs cost at least three units.** For two adjacent pairs with at
> least three free vertices between them on each side, the degree change is at most f_b(4) − 3 for every uniform chirotope with the
> half-space condition, at every odd V ≥ 13 — the true value at 15 and 17 vertices. Same method as the thirteenth addendum, with a
> two-level case split (459 cases in four length classes); V = 11 is the one exception. Proof, computations and the independent
> review are in [n4-two-pairs-third-unit/](n4-two-pairs-third-unit/README.md).

> **New (2026-12-03, thirteenth addendum): n = 4, an adjacent pair and one more vertex.** Exact computations at 11–21 vertices show a
> parity rule: the pair and a third vertex cost two units exactly when both free arcs have even length ≥ 4. We prove the upper half of
> the rule for every odd V. The proof keeps only the relations among seven points and one moving pair of free points, counts edge by
> edge, and closes with a 25-case split whose tables repeat with "+3 per two points", so one finite computation covers all V. Proof,
> computations and two independent reviews are in [n4-pair-and-single/](n4-pair-and-single/README.md).

> **New (2026-12-03, twelfth addendum): n = 4, many far adjacent pairs — each costs a unit.** If U consists of k adjacent pairs, each
> at least four free vertices from the next, then |deg| ≤ f_b(2k) − k for every uniform chirotope with the half-space condition (and
> every real map with it). Plain slots are bounded by hand; the slots of one pair next to another pair by a "cross lemma" with
> machine-checked proofs, which for gaps ≥ 6 holds in every single ordering with all hypotheses on ten points. Proofs, certificates and
> two independent reviews are in [n4-far-pairs/](n4-far-pairs/README.md). (It uses tools from the eleventh addendum, which follows shortly.)

> **New (2026-12-01, tenth addendum): n = 4, the depth law for two more shapes.** For a half-space set made of an adjacent pair with a vertex at distance 2 on each side, {−2, 0, 1, 3}, the depth law holds at odd V ≥ 9: sign patterns stop one unit short, and in that last case five consecutive vectors would satisfy a positive linear relation, which a half-space set forbids (attained at V = 9). For a block of ℓ ≥ 3 consecutive vertices plus k far vertices, the bound h(V−2−h)/2 holds whenever V ≥ 3k + ℓ + 8 — the depth law for that shape at odd V. Also an exploratory computer scoping of which shapes a proof of the maximal degree needs. Proofs, exact checks and the independent review are in [n4-shapes/](n4-shapes/README.md).

> **New (2026-12-01): a neighbouring problem — simplicial maps from 3-spheres to the boundary of the 4-simplex (vertex colourings).** Non-polytopal 3-spheres carry non-degenerate simplicial maps of every degree, which answers Question 42 of Basak–Gupta–Trivedi (arXiv:2409.00907) negatively. A census of all 247,882 ten-vertex 3-spheres finds a maximum degree of 6, on exactly one sphere. Combined with Q. Wang's recent preprint, it gives the least number of vertices n + 8 for degrees 7–10 in every dimension n ≥ 4. Version 6 (2026-12-09) is joint with Qihang Wang (Peking University) and extends the non-degenerate examples to every dimension n ≥ 3. Note, code, data and the independent check are in [colourings-10/](colourings-10/README.md). Preprint on Zenodo: [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25016384.svg)](https://doi.org/10.5281/zenodo.25016384)

> **New (2026-12-01, ninth addendum): n = 4, neighbouring vertices.** A fan slot covers exactly when four signs agree, so neighbouring vertices share facet signs. For an adjacent pair at odd V ≥ 7 the degree changes by at most 2b − 2 (tight), and for one adjacent pair among spread-out vertices at distance ≥ 3 the bound h(V−2−h)/2 of the eighth addendum holds for every h — the depth law for that shape at odd V. Sign-pattern arguments cannot go much further: they fail for a pair with a gap of 2 beside it and for pairs spaced 3 apart, and a conjecture in between was refuted in review. Proofs, exact checks and the independent review are in [n4-adjacent-pairs/](n4-adjacent-pairs/README.md).

> **New (2026-12-01, eighth addendum): n = 4, the depth law for spread-out vertex sets, and the exact maxima at 14 and 15 vertices.** If no two of the h negated vectors are neighbours on the cycle, the degree changes by at most h(V−2−h)/2, for every map and every h (Theorem P); at odd V this is exactly the depth law for such sets, for every h at once. Also: half-space triples at even V have |deg| ≤ 3b − 2, and a new SAT encoding proves the depth law with machine-checked proofs for every h at V = 12, 13, 14, so **the maximal degree on C(14,4) is exactly 15 and on C(15,4) exactly 21**. The range h ≤ b of the depth law is necessary (counterexamples above it). Proofs, exact checks, 13 configurations at the bound and two independent reviews are in [n4-sparse-and-V14/](n4-sparse-and-V14/README.md).

> **New (2026-11-30, seventh addendum): n = 4, link degrees and a depth law.** On the cyclic polytope C(V,4), negating the vectors on one side of a hyperplane changes the degree by an inclusion–exclusion sum of link degrees, and every vertex has link degree at most ⌊(V−3)/2⌋ = b. We conjecture a depth law: if only h ≤ b of the vectors lie on one side of a hyperplane, then |deg| ≤ hb − h(h−1)/2 (at h = b this is the constant 1/8 for cyclic polytopes). We prove it for h ≤ 2 for every V by hand, and odd V from even V − 1; an independent referee proved it for all h when V ≤ 12 by computer. Also: a bound for maps whose facets all have one sign, a "two views" identity, and a correction to the fifth addendum (the even-V values are attained on C(V,4) itself). Proofs, exact checks and two independent reviews of the h = 2 proof are in [n4-depth-law/](n4-depth-law/README.md).
>
> **New (2026-11-29, sixth addendum): n = 4, three routes to the constant 1/8 that do not work.** The fifth addendum reduced the constant 1/8 on cyclic polytopes to one statement: some pair of neighbouring vertices can always be removed at a cost of at most ⌊(V−3)/2⌋. Three natural ways to prove it for all V fail: the sum of the pair costs can exceed the needed bound (explicit integer map at V = 14); the number of hyperplane cuts does not bound the degree (polygons cut at most 6 times with arbitrarily large degree, found by the referee); and only few pairs are forced to be cheap (5 at V = 12). Also: our extremal polygons agree in linking number and plane sections with Mikhalkin–Orevkov's maximally writhed knots. 25 of the computer proofs come with machine-checked certificates. Details and an independent review are in [n4-cuts-and-cheap-pairs/](n4-cuts-and-cheap-pairs/README.md).
>
> **New (2026-11-28, fifth addendum): n = 4, removing two vertices on a cyclic polytope.** Removing one vertex from a map on the cyclic polytope C(V,4) changes the degree by at most ⌊(V−3)/2⌋ (proved). Some pair of neighbouring vertices can always be removed at the same total cost: verified by computer for 7 ≤ V ≤ 13 at every degree, with two independent encoders. If this holds for every V, the maximal degree on cyclic polytopes is exactly our (V−1)(V−3)/8 (odd V), i.e. the constant 1/8. Four natural strengthenings are false (explicit integer counterexamples), and the statement reduces to one about an open polygonal path in R⁴. Open for V ≥ 14. Statements, proofs, programs and an independent review are in [n4-two-removal/](n4-two-removal/README.md).
>
> **New (2026-11-28, fourth addendum): n = 4, cyclic polytopes and linking numbers.** For a system whose Newton polytope is a cyclic polytope with all N exponents as vertices, the topological degree (by Bihan's formula) equals, up to sign, half the linking number, in the 3-sphere, of the closed N-gon through the coefficient vectors with its antipodal image. The topological core is a theorem of Julia Viro on self-linking in projective space; the identification with Bihan's degree is new. Our systems of degree (N−1)(N−3)/8 are polygons on torus curves. Open: how large can that linking number be for an N-gon? Proof, checks and an independent review are in [n4-linking/](n4-linking/README.md).
>
> **New (2026-11-28, third addendum): n = 4, neighbourly spheres.** On every neighbourly triangulated 3-sphere with at most 10 vertices the degree of a vertex map is at most ⌊V(V−3)/8⌋. For 10 vertices the maximum is exactly 8, attained on three of the 3,540 spheres (explicit integer maps). Our record polytopes with 10, 12, 14 vertices and the cyclic polytopes with 9, 11, 13 vertices cannot carry a larger degree than the known one. A natural stronger inequality is false (explicit counterexamples). The exact test per polytope type, three lemmas with proofs and an independent review are in [n4-neighbourly/](n4-neighbourly/README.md).
>
> **New (2026-11-27, second addendum): n = 4, N = 14.** An explicit system with 14 monomials has topological degree 16, one more than our cyclic construction gives; the referee also certified its 30 positive solutions (signed count -16). See section 3 of [n4-records/](n4-records/README.md).
>
> **New (2026-11-27, addendum): n = 4, N = 12, and spheres that are not polytopes.** An explicit system with 12 monomials has topological degree 11, one more than the cyclic construction gives. On triangulated 3-spheres with 12, 13, 14, 16, 18, 20 vertices there are vertex maps of degree 13, 16, 17, 25, 35, 41, above the best polytopal values known, and none of these spheres is the boundary of a polytope (short checked proofs). Certificates and an independent review are in [n4-records/](n4-records/README.md).
>
> **New (2026-11-27): n = 4, every N.** (N−1)(N−3)/8 ≤ max |deg F| < (3N² − 11N)/16 for odd N: a new upper bound for all sign patterns (better than Bihan's for N ≥ 9) and an explicit family on cyclic polytopes. The maximum grows like c·N² with 1/8 ≤ c ≤ 3/16. Proofs, explicit systems and an independent review are in [n4-bounds/](n4-bounds/README.md).
>
> **New (2026-11-26): n = 4, k = 5 and n = 5, k = 4.** D(4,5) = D(5,4) = {0, 1, …, 8}: with n = 4 variables and N = 10 monomials the maximal topological degree is 8. Over all triangulated 3-spheres with 10 vertices the maximum is 9, attained only on a non-polytopal sphere. Details, checked proofs and an independent review are in [n4k5/](n4k5/README.md).
>
> **New (2026-11-26): the case n = k = 4.** D(4,4) = {0, 1, …, 6}: the maximal topological degree with n = 4 variables and N = 9 monomials is 6 (Bihan's bound is 13). Explicit system, computer-assisted upper bound with checked proofs, and an independent review are in [n4k4/](n4k4/README.md).

**Main result (version 3):** for every k ≥ 1,

  **D(3,k) = {0, 1, …, ⌊(3k+4)/4⌋}**, and, by Bihan's H-duality, **D(n,3) = {0, 1, …, ⌊(3n+4)/4⌋}** for every n ≥ 1.

So the maximal topological degree for n = 3 with N monomials is exactly ⌊(3N−8)/4⌋.
- The upper bound is a Gauss–Bonnet argument.
- The lower bound comes from base cases N = 5…8 plus a 7-vertex "gadget" glued on repeatedly. Degree is additive under gluing along a triangle, and each gadget adds 4 monomials and raises the degree by 3.
- Explicit systems attaining the bound for N = 5…16, all exactly verified, are in [data/sharp_family.json](data/sharp_family.json). Check them with `python3 verify/verify_family.py`.
- The gadget is [data/gadget.json](data/gadget.json); check it with `python3 verify/gadget_exact.py data/gadget.json`.
- The base cases V₀ = 4, 5, 6 are in [data/base_cases.json](data/base_cases.json); the gadget itself is the V₀ = 7 base. The proof uses only these four tiny vertex maps plus the gadget.
- An independent cold review (in a separate session, with separately written code) confirmed the systems, both lemmas, the induction, and novelty.

History: D(3,3) = {0,1,2,3} (v1), then the N = 8, 9 addendum (v2), then all N (v3), all on 2026-11-26.

This answers the first open case in F. Bihan, *Descartes' rule of signs for the topological degree* ([arXiv:2611.34336](https://arxiv.org/abs/2611.34336), §6). The same question appeared earlier in [arXiv:2610.29808](https://arxiv.org/abs/2610.29808) v1, Oct 21, 2026.

**Note (3 pages):** [note/D33.pdf](note/D33.pdf) ([LaTeX source](note/D33.tex)).

## Statements

**Upper bound.** Let F : ℝ³₊ → ℝ³ be a fewnomial map with N monomials, where all maximal minors of the exponent matrix and of the coefficient matrix are nonzero. Let V be the number of vertices of the Newton polytope, and p, q the numbers of its facets whose image triangles are positively, respectively negatively, oriented. Then

  4·|deg F| ≤ max(p, q) + V − 4 ≤ 3V − 8 ≤ 3N − 8.

Consequences:
- For N = 7 this gives |deg F| ≤ 3, which improves Bihan's Theorem C (|deg F| ≤ 4).
- For every N ≥ 7 it is strictly stronger than Theorem C.
- Through Bihan's H-duality (Theorem D), D(n,3) ⊆ {0, …, ⌊(3n+4)/4⌋}.

The proof is a signed spherical Gauss–Bonnet count on Bihan's piecewise-linear model of the degree. Each vertex winding w_v satisfies 2·w_v ≤ (number of positive triangles at v) − 1, because every triangle angle is less than π. The relation 4·deg = 2·Σ_v w_v − (p − q) used there follows from Hattori and Masuda, *Theory of multi-fans* (2003), equation (3.1) and Corollary 3.2.

**Lower bound.** An explicit system with n = 3, N = 7 and deg F = 3. Exponents:

```
a = (13,11,18) (25,10,1) (18,18,8) (5,18,1) (0,10,6) (5,0,0) (17,2,6)
```

Coefficients:

```
C = [ -2   2  -7   9   3  -4    2 ]
    [ -6   2  -1   3   9  -3    2 ]
    [  7  10  -7   3  -4  -9  -10 ]
```

The system is in [data/system_deg3.json](data/system_deg3.json). Systems with the same exponents and |deg F| = 0, 1, 2 are in [data/small_examples.json](data/small_examples.json). So every value in {0, 1, 2, 3} has an explicit, exactly verified example.

## Addendum (same day): the bound is attained for N = 8 and N = 9

The system in [data/system_N8_deg4.json](data/system_N8_deg4.json) has n = 3 and N = 8 monomials, with (U_A) and (U_C). Its degree is **deg F = −4**:
- The exact Theorem A computation gives −4.
- The signed-area formula gives −4, with all 12 triangles negatively oriented.
- Numerically there are 6 positive zeros, each Krawczyk-certified (one at x₁ ≈ 1.33·10⁴), with Jacobian signs +,−,−,−,−,−.

So **D(3,4) = D(3,5) = {0, …, 4}**, and by H-duality D(4,3) = D(5,3) = {0, …, 4}. The bound ⌊(3N−8)/4⌋ is therefore attained for every N ≤ 9. The first open case is N = 10, where it allows |deg F| = 5.

The boundary complex is the 8-vertex triangulation with valences (5,5,5,5,5,5,3,3). The vertex map is a 4-sheeted branched cover with vertex windings −2 at the six valence-5 vertices and −1 at the two valence-3 vertices, which is exactly the equality case of the proof. It was found by enumerating all 223,440 labelled triangulations of S² on 8 vertices and, for random vertex images, maximising the degree over all of them ([verify/search_n8.py](verify/search_n8.py)).

```sh
python3 verify/verify_exact.py data/system_N8_deg4.json
python3 verify/indep_verify.py data/system_N8_deg4.json
python3 verify/roots_krawczyk.py data/system_N8_deg4.json 20000
```

## Verification

```sh
pip install numpy scipy sympy mpmath

# exact (rational arithmetic, stdlib only): (U_A), (U_C), facets, Theorem A for several generic u
python3 verify/verify_exact.py data/system_deg3.json

# independent exact verifier (sympy), plus the signed-area cross-check
python3 verify/indep_verify.py data/system_deg3.json

# numerical zeros: 5 positive zeros, each certified by an interval Krawczyk test; Jacobian signs sum to 3
python3 verify/roots_krawczyk.py data/system_deg3.json 3000
```

Expected:
- **Theorem A:** `deg F = 3` for every u.
- **Signed area:** `3.000000000000`, with all 10 triangles positive.
- **Zeros:** 5 positive zeros with Jacobian signs +,+,+,−,+.

The exact Theorem A computation is the proof. The zero computation is independent corroboration; completeness of the zero list is not claimed.

## How it was found

Bihan's Lemma 2.1 identifies deg F with the degree of the vertex map ∂P → S², a_s ↦ C_s. Riemann–Hurwitz and the angle bound showed that a degree-3 map must be a 3-sheeted branched cover on the 7-vertex triangulation with valences (6,5,5,5,3,3,3). [verify/search_hexagon.py](verify/search_hexagon.py) finds one in seconds. The exponents are a realization of that triangulation, perturbed to satisfy (U_A).

## Credits

Laughing Bear, working with Claude (Anthropic). The search, the proof and the verification code were produced with Claude. An independent re-verification was done in a separate session, with separately written code (`indep_verify.py`, `roots_krawczyk.py`).

MIT License.
