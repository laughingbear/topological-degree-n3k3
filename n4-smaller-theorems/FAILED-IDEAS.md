# Ideas that failed (Addendum 55)

> **Status.** Written on 25 December 2026 and revised on 26 December. It was read by sessions of Claude that did not write it, and their repairs are worked in; the last small repairs, and the lines on later Lean checks, have been read again only by the session that put them in.
>
> **Who did this and who checked it.** Ideas, counterexamples, programs and reviews are the work of Claude (Anthropic), working with Laughing Bear. All readers were Claude too. No human has checked this work, and it is not peer-reviewed. Nothing in this file is checked in Lean, except where a row says so.

This is a list of ways that do not work, so that nobody has to try them again. Table 1 holds only ideas whose failure is **proved or exact** (row 12 is an exception and says so). Table 2 holds ideas that we gave up for a weaker reason: a search, or a judgement. An idea in Table 2 may still be right.

**The two questions.**
- *Degree question.* The surface of a shape in 4-space has V corners, E edges and F cells (tetrahedra). A map to the 3-sphere that is given on the corners has a degree. How large can the degree be against V²? The goal is 1/8 of V² (Bihan's question for four variables; see Addendum 50).
- *Triangle question.* A convex shape in 4-space has n corners, and its surface is made of tetrahedra. Choose triangles of the surface, no two with a common edge ("members"). Must their number be a vanishing share of n²? We expect yes. A yes would settle the first question at 1/8.

**Words.** *All edges present*: every two corners are joined by an edge. *Straight sphere*: a triangulated 3-sphere drawn with flat tetrahedra in 4-space, all seen from one inner point without overlap, but not convex. *Free triangles*: triangles in 3-space, no two crossing, no two with a common edge. *Common heights*: the points can be lifted into 4-space so that all the given triangles become faces of the convex hull. By a *view* we mean what one sees from a point of 3-space.

**Tags.** EXACT: whole-number or fraction arithmetic, or a checked finite list. PROVED: a written proof. "Two readers" means that two readers (Claude) who did not write the proof derived it again. Numbers P... are our pages, B... our reviews.

## Table 1. Failed, with a proof or an exact counterexample

### 1a. Ideas on the triangle question

| no. | idea | why it fails, exactly | tag, page |
|---|---|---|---|
| 1 | Use only that the surface is a sphere, or only that its tetrahedra are flat and do not overlap. | Straight spheres have about V²/18 members (order V² for every large V). So a proof must use convexity, not only straightness. | PROVED, two readers, Lean (P822, B340, B341; see the addendum on straight spheres) |
| 2 | Cut the shape by all planes through one fixed point, and count what each cut meets. | All cuts through one point look the same for a straight sphere as for a convex one. Only the cuts through all points together know convexity. | PROVED, two readers (P823, B342, B426) |
| 3 | Show that a flat plane through the shape meets few members. | In the straight spheres one plane through the centre meets every member. The step has to use convexity, and the idea gives no way to do so. | EXACT, run again by two readers (P863) |
| 4 | Compare the members two at a time. | Two triangles in 3-space that do not cross always have common heights. So a contradiction from two members says only that they cross. Free triangles in 3-space can be of order n² (Pak). | PROVED, two readers (P824, B343, B427) |
| 5 | Compare the members three at a time: if every three have common heights, all have. | Four triangles with 12 different corners: every three have common heights, all four do not. It also fails inside a complete 7 × 7 pattern: 47 of its 49 triangles can be placed with every three fine and the whole not. | EXACT (P866, B384; P924, B441; example in Part 2, B5.3) |
| 6 | The number of members is linear in n, or n times a power of log n. | There are convex shapes with order n^(3/2) members (Nevo, Santos, Wilson). | Published; own exact families agree (P671, P680a) |
| 7 | Find a balanced cut by a plane that crosses few pieces of the surface. | There are point sets in which every balanced division of the points, by a plane or not, cuts order n² pieces of the surface. | PROVED, one reader, EXACT to n = 124 (P665, B201) |
| 8 | Find one determinant that the members force to have a fixed sign, against its true sign (a short certificate). | No pattern of zeros that comes from members forces the sign of such a determinant. Sizes from 8 on are excluded by hand, sizes 6 and 7 by running through all cases that are left: 10,737,573 for size 6, and 46,104,744 and 22,481,940 for the two kinds of size 7. Not covered: rows that belong to tetrahedra, and weights that are polynomials in the entries. | EXACT, two programs (P824, B343, B427) |
| 9 | Average over random parts of the point set, or over smaller sizes. | The formulas are true. But a random part of r·V corners keeps each triangle with chance about r³, and it is compared with (r·V)². So a share ε of V² becomes a share of about r·ε. Random smaller parts look thin even if the whole is dense, so an average over them cannot see whether the share at the full size is zero. | PROVED, one reader each (P692, B188; P824, B343) |
| 10 | Compare a large shape with its small parts, and get a gain below 1. | The share of n² cannot jump (Part 2, B2), but the comparison gives only a constant factor above 1. A factor below 1 is the statement itself. | PROVED, one reader (P867, B383) |
| 11 | Forbid a finite list of small patterns of members. | All 84 patterns of e ≤ 7 triangles on at most e + 3 points, no two triangles with a common edge, occur in convex shapes. The patterns that are known to appear in every dense family were convex in every case that we built (up to 48 points and 45 triangles). A longer list is not excluded: in tables of groups large forced patterns do give a contradiction (see the addendum on complete grids). | EXACT (P674, B154; P928, B447) |
| 12 | For a polygon with moving heights: use only the order in which diagonals change, not the times. | The honeycomb rule changes no diagonal back and had about m²/32 triangles at every size that we ran. If it does so for all sizes, the idea is dead; that is not proved (this row belongs to Table 2 in the strict sense, see row n there). | EXACT for 580 pairs of parameters up to m = 138 and for m = 222, no proof for all sizes (P864, B381) |
| 13 | For the same polygon: one long row of changes forth and the next row back is impossible. | Explicit heights do it for every length. | PROVED, one reader each, EXACT to length 64 (P869, P870, B386, B387; Part 2, B4.4) |
| 14 | For the same polygon: the two rules behind the six-triangle theorem prove the whole statement. (Rules: four corners change their diagonal once; five corners always form a fan.) | With a free order of time whole largest packings, about m²/6 triangles, pass both rules for m = 7 to 12. | EXACT, two programs (P874, B392; P875, B394) |
| 15 | One group of corners in a plane: count the height levels at each point of the other groups. | Two exact rules have order n levels at order n points, with all levels disjoint. Their triangles share edges, so only the condition "no common edge" can help. | PROVED, one reader, EXACT to n = 66 and 120 (P829, B348) |
| 16 | One group on a curve: count how often the curve comes back to a cell. | Both counts that one would use can be of order n² at the same time. | PROVED (P830, B350) |
| 17 | One group of centres: each pair of centres changes places only a bounded number of times, O(n) in all. | With free weights 2(N−1)r changes occur for 2r members: 24, 140, 760 in the runs. | EXACT (P727, B249, B250) |
| 18 | One group of centres, members in one region of signs: at most C·n·(log of the range of weights and angles) members. | A leaning family has at least n^(3/2)/8 members there. | PROVED, one reader (P684, B180, B182) |
| 19 | In a shape that grows corner by corner, only o(V²) triangles have their corners in three different clusters. | One rule gives at least (V−4)²/4 of them: 7, 17, 37, 65, 101, 145, 289 for V = 9, 12, 16, 20, 24, 28, 38. They all hang on about V/2 edges, so they do not give many edge-disjoint members. The triangle question for these shapes stays open. | PROVED, one reader; EXACT, two programs (P728, B251, B252) |
| 20 | The theorem on faces with zero height difference (Part 2, B9) holds one dimension higher, where the statement is false, so it can be pushed down. | One dimension higher the theorem itself is false: positive 3 × 3 matrices give a counterexample. | PROVED, one reader (P654, B130) |
| 21 | Patchworks (flat pieces with lifted heights, Part 2, B6) never contain three members in a circle; or they are richer than convex shapes. | Nine points, exact: a patchwork with a circle exists. And if convex shapes have only a vanishing share of n², so have patchworks with a fixed number of layers. (That their share is never larger is not shown.) | EXACT and PROVED, one reader (P924, B443) |

### 1b. Ideas on the degree question

| no. | idea | why it fails, exactly | tag, page |
|---|---|---|---|
| 22 | A clean bound without V: 4·degree ≤ E − 6, or 4·degree ≤ F. | The 600-cell (120 corners, 720 edges, 600 cells) has a map of degree 191, and 764 is above 714 and above 600. | EXACT (P650, P651, B128) |
| 23 | 4·degree ≤ E + b·V with one fixed b. | Convex shapes: covers of the 600-cell have degree 191p², V = 100p² + 20p, E = 700p² + 20p, so b ≥ 0.64 is needed. **For b ≥ 0.64 the bound is open for convex shapes.** Closed 3-dimensional spaces in general: covers of an 18-corner sphere have degree 35p², V = 18p, E = 117p² + 18p, so 4·degree − E = 23p² − 18p, and no b works. | PROVED and EXACT (P651, B128; B124, B210) |
| 24 | Use only that the space is a closed, oriented 3-dimensional space. | For these spaces the constant is at least 0.1395, above 1/8. So a proof of 1/8 must use more. | PROVED, one reader, with an exact certificate (B124, B210) |
| 25 | The cyclic shapes are the best for every V. | A shape with V = 16 and 98 cells has a map of degree 23; the cyclic shape gives 21. | EXACT, three programs (Part 1) |
| 26 | All edges present: remove corners one at a time, and find a corner whose removal costs little. | The step that this idea needs is equivalent to the goal, so nothing is gained. Fixed small costs are not available either: in an exact shape with V = 18 every corner costs at least 23. | PROVED, two readers; EXACT (P765, B281, B422; P762, B436) |
| 29 | At most V(V−3)/4 edges lie in exactly three cells, also when a few pairs of corners are not joined. | A shape with V = 10 and five pairs missing has 20 such edges, and V(V−3)/4 = 17.5. With all edges present the bound is a theorem for V ≥ 7. | EXACT (P701, B203) |
| 30 | Count sets of four corners and force an edge that lies in exactly four cells. | For V = 15, 21, 25, 31, 41 there are exact flat arrangements, one of V − 2 points for each edge, that meet every such count without the edge. They are solutions of the counts, not shapes. | EXACT, two programs (P824, B343, B427) |
| 31 | Close each bundle of members by a disc, at a cost that depends only on the crossings. | One centre with n members and no crossing at all breaks the inequality, for n = 4 to 64. The closing step as first written also has an exact counterexample. | EXACT (P700, B195, B212) |

Rows 22 and 23 use the 600-cell and its symmetries, which are classical. The numbers were computed again in our reviews.

**What the failures have in common.** This is a remark, not a theorem. An idea that uses one view, one cut, one order or one number per member is also true for spheres that are not convex, where the answer is different. An idea that adds up a budget gives every member its fair share and stops there. The ideas not yet excluded all look at three or more members at once.

## Table 2. Given up for a weaker reason

The reason in this table is a search or a judgement; at least two readers looked at each of the judgements, or a reader at the page named. These rows are not results. Numbers and letters that are missing in the two tables belong to rows that no reader had read; they were left out.

| no. | idea | why we stopped | kind of reason |
|---|---|---|---|
| a | Move a viewpoint along a line and add the points one after another. | What one gets is true for every step-by-step building of an abstract sphere. The step that is missing is the statement itself. | judgement of two readers (P863) |
| b | Count all possible shapes and compare with the number of members. | At most about 16·n·log n free choices. The same count holds in 6 dimensions, where the statement is false. | judgement (P865) |
| c | Take a best position and use its balance equations. | The equations are averages. They also hold in higher dimension and for every part of the family. | judgement (P865) |
| d | Local pictures must repeat, and repetition forces a lattice. | True for abstract spheres too. | judgement (P865) |
| e | Cover all faces by few edges. | Every cover we found is the same statement in the form of a cover. | judgement (P865) |
| f | Pass to a tiling of 3-space by convex cells. | An equivalent form; no step was found. | judgement (P863) |
| h | Families in which no viewpoint sees members in a circle (three members, or any number) have o(n²) members. | Stronger than the triangle statement. Neither proved nor broken. Exact grids of 45 to 58 members show that "no circle of three" is weaker than convexity. | open (P860, P866, P921, P924) |
| i | Two groups on two skew lines, third group on a round sphere: only O(n) members. | Counts 42, 130, 354, 898, 2178, 5122, 11778 on 70 to 5350 points grow faster than n up to that size. No proof for all n. | exact counts, finite range (B187, B200, B213) |
| j | For corners joined by an edge: removing one of the two is always cheap (all edges present). | The saving is at most the number of cells at the edge minus 3, so near 1/6 one needs an edge in about 2V/3 cells. Not disproved. | judgement on a proved bound (P742, B260, B435) |
| m | Two long rows forth and back twice, in the polygon with moving heights. | In the natural order of time it is impossible (six-triangle theorem). In other orders of time it is not decided. | open (P873, P874) |
| n | The honeycomb has m²/32 triangles for every size. | The rule was run to m = 222. No proof for all sizes was written. | search (P864) |
| o | Add up a budget: lengths, areas, angles, volumes. | In the exact families every member gets its fair share of each sum we tried, so the sum allows order n² members. A cleverer sum is not excluded. | judgement, with exact families (P863) |

