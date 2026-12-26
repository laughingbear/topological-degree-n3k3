# B362: cold reading of the Lean check of P822, with P902 and the draft, 2026-12-25

## Verdicts
1. **Remark B341: SAME as `OneSetFillings`; `OneSet` is a little STRONGER** (the fillings differ even up to names). Proved in Lean, no assumption left. No trivial way to make it true.
2. **Theorems 1 and 2 of P822 section 1: SAME** as `Theorem1`, `Theorem1all`, `Theorem2`, with "straight 3-sphere" = complete fan of flat-sided cones. (That this is a triangulated 3-sphere is on paper only.)
3. **Draft: every sentence about Lean is true except one table row, which says too much** (R1); one more row is out of date (R2). Credit right and complete as compared with P822.
4. **P902: one LARGE step, Lemma C.** The rest is small or middle. One step (moving the A-corners) can be dropped.

P822.md and P902.md look complete: no gap, no sign of shortening.

## Part 1
**In words.** `OneSet`: for every eps > 0 and all large n there are n different vectors, chosen FIRST; then there are at least 2^((3/64 - eps)n^2) lists of tetrahedra on the names 0..n-1, so that every list, placed at these same vectors, is a complete fan of 4-corner cones and uses all n names; no two lists are equal up to renaming. `OneSetFillings`: for the same eps, n there is one set X of exactly n vectors, none zero, no two on one ray, and at least so many different complete fans whose set of corners is exactly X.
**Order.** eps, then n0, then n, then the vectors, then the complexes: the order wanted. The vectors may depend on eps; the page has one o(1). This is the same thing: for each n take the smallest eps = 1/k with max(n0(1),...,n0(1/k)) <= n.
**Trivial?** No. The base is 2 and the power is a real power, so the family is never empty and really grows. The definition excludes corners on one ray (`corner_ray`). I proved (`not_twice`) that two fillings on the same corners with the same cones are the same filling, so none is counted twice.
**Machine-checked by me.** The whole chain of 31 files (TwoPolygons, LeanShapes, StraightSph up to Rays) compiled from source into B362/out, with the project's own build folder taken off the path; Mathlib was used as built. `oneSet`, `oneSetFillings`, `p822`: only propext, Classical.choice, Quot.sound. `leanchecker` ran the 12 StraightSph files through the kernel again: no complaint. Text search: no sorry, axiom, native_decide, unsafe, own notation or instance; one harmless tactic macro in LeanShapes/Moves; no shadowed name in the statements.
Own facts in `T.lean` (same three axioms): `OneSet` written out by hand is the same statement; no straight sphere is empty; `not_twice`; one set of n vectors with 2^(n^2/32) fillings; `G_same` and `half` (Part 4).
**Own exact computation** (`fan.py`, whole numbers, written from P822 only; far or near decided by the turning sign itself):
| m | free switches | choices run | different | sets of corners | V |
|---|---|---|---|---|---|
| 5 / 6 / 7 | 1 / 3 / 5 | all: 2 / 8 / 32 | 2 / 8 / 32 | 1 each | 14 / 16 / 19 |
| 8 / 9 / 10 | 8 / 12 / 16 | samples: 21 / 22 / 22 | 21 / 22 / 22 | 1 each | 22 / 24 / 27 |

For each: every triangle in exactly two tetrahedra on opposite sides, 20 random vectors covered once, edge B_j C_(k+1) present exactly for switched cells. m = 5, 6: all pairs of cones meet exactly in the common face. A damaged complex is rejected.

## Part 2
Theorem 1: every m >= 3, exactly 3m corners, exactly floor(m^2/2) triangles, each a face of a tetrahedron, two of them share at most one corner. Same. Bracket: every n >= 9 with floor(floor(n/3)^2/2), which is n^2/18 - O(n). Same, and more exact. Theorem 2: "o(1)" written with eps, "different" = not equal under any renaming, exactly n corners. Same.

## Part 3
True as far as I can compare with the files: version 4.37.1, three axioms, the definition, both numbered statements, "not checked" list, "explicit vector" (`z0`), "signed sums" (`cnt`, `cnt_const`), "free cells a little lower" ((m-3)*floor((m-3)/3) against ((m-3)^2-1)/3), abstract, status box, introduction. "A chosen vector on every ray" is backed by `corner_ne`, `corner_ray`.
- **R1 (repair).** Table: "Lean statements of Section sec:lean compared ... by 2 readers". The statement on ONE SET OF RAYS (`OneSet`, in the new file) was, by what P822 and my task say, compared by one reader only, me; the first reader saw Theorems 1 and 2, from a shortened copy. Write: "Theorems 1 and 2: 2 readers, the first with a shortened text; the statement on one set of rays: 1 reader".
- **R2 (repair).** Row "This text as a whole": those readers cannot have seen the new Lean section. Say so.
- **Credit.** Pak for the points, Nevo, Santos and Wilson for stripes, cone corners, local choices and division by n!: present in "What is new", in the Lean section and in the acknowledgement; same as P822, and more generous on the choices. The Lean source files name neither; add it before they go public. Not checked: the two papers themselves.

## Part 4: what P902 still needs in Lean
**Already there:** same corners for all choices (`corners3`); different choices give different edges (`edge_yes`, `edge_no`, `cx_inj`); all tetrahedra of T and of p*G turn positively (`T_pos`, `G_pos`); border of T is G (`border`); "closed, positive, one vector covered once, so a fan" (`fan_of_closed`); extra corners (`step`, `pad`). Theorem 3 itself, and its star-shape and filling claims, are NOT covered.
**Small:** definition of a triangulation of a point set in 3-space, and Theorem 3 as a statement; G the same for all choices (P902 2(a): done in my `T.lean`, `G_same`); final count, without n!; linear bound for the corners of G.
**Can be dropped:** moving A_i to (eps,0,1,a_i). The form w + x is positive on all A, B, C and p, and negative on o (`half`). So cut with the 3-space w + x = 1 instead of w = 1; no sign has to be checked again.
**Middle:** from fan to tetrahedra in 3-space; G star-shaped around p (2(c)); T and p*G fill the same body; gluing T and Z, with `fan_of_closed` for T + Z + outer cap, and convex hull = octahedron; extra points inside a tetrahedron of Z for the n in between.
**LARGE: Lemma C.** Cutting a surface by three planes, prisms, cutting polygons with straight corners into triangles, removing corners one by one, and "some corner has degree at most 6", which needs the corner-edge count (Euler) of a triangulated sphere. So P902 is not a small job.
Own numbers (m = 5..8, all choices): G always the same, all corners of T on G, tetrahedra of T 26, 38, 54, 73 (P902's table agrees; it has no m = 7).

## What kind of check
Machine-checked: Part 1 statements, Theorems 1 and 2, facts in T.lean. Computed exactly: tables above, small m only. Read: definitions, statements, Rays.lean, Thm2, final steps of Thm1, Pad, Fan3; other proofs left to the kernel. Not checked: literature, novelty, the paper proofs of P902 line by line, the draft's proofs, who the earlier readers were. P846 to P848 not read.
