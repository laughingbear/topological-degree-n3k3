# B542: report on draft c, straight spheres (README.md of 12-25)
**Verdict: READY AFTER REPAIRS.** No theorem is wrong. No step of a proof is wrong. One remark lacks its reason (found and given in 1), one sentence says a little more than is proved (2), one word is wrong (3), and the Lean tags at Theorems 1 and 2 need the limit that section 9 states correctly (4). All repairs are texts to swap in; none needs new work.

## Findings (old text copied, each occurs exactly once in the draft)

**SERIOUS (gap in a proof) 1. Remark after Theorem 6, small moves of the corners. '7 relations in a space of dimension 6' gives SOME relation after a move, but it stays positive only if the seven rows have rank exactly 6. The draft does not say so (page P922 only reports it as computed: 'cancelling space, dimension 1'). It is true: I found one 6 x 6 minor (rows f1 to f6, columns A_0, A', b_-1, b_0, b_2, k_0) that is a product of factors, all positive. Section 13 uses this remark too.**

OLD:
```
They stay dependent wherever the corners lie. As all signs are strict, the bound stays true when the corners are moved a little.
```
NEW:
```
They stay dependent wherever the corners lie. Their rank is exactly 6: the 6 × 6 determinant of the rows f1 to f6 and the columns of A₀, A′, β₋₁, β₀, β₂, κ₀ is q⁻⁵(q − 1)²(q + 1)⁷·D₀D₁D₂Γ·(q² − 5q + 5 − S(q − 1)) > 0 (computer algebra). So the relation between the seven rows is the only one up to a factor, it changes continuously with the corners, and its seven weights stay positive when the corners are moved a little. So the bound stays true for small moves.
```

**SERIOUS (statement a little stronger than the proof) 2. Theorem 5, second sentence. The step from 'faces of one convex shape' to 'common heights' needs 0 in the inside of the shape (section 1 says so itself; P922 says 'rays from an inner point'). The page P924 leaves it out too.**

OLD:
```
In particular, at most V − 5 of them can be faces of one convex shape with corners on these rays, for any heights.
```
NEW:
```
In particular, at most V − 5 of them can be faces of one convex shape that has its corners on these rays and contains 0 in its inside, whatever the heights are.
```

**SERIOUS (wrong word) 3. Section 8. K[W] is in general not a ball: in the cyclic shape with 7 corners many cuts leave a part without any tetrahedron (an edge, a few triangles). Only the piece of the surface on that side is a ball. And 'when not empty' is not enough: if one part is empty, the other is all of K and has Euler number 0. The proof uses only the Euler number and is not touched.**

OLD:
```
and both parts of every cut (when not empty) are balls, so χ = 1.
```
NEW:
```
and whenever both parts of a cut are non-empty, each of them has χ = 1. (The piece of the surface on one side of the hyperplane is a ball, and it can be shrunk onto K[W]. K[W] itself need not be a ball, it can be a single edge.)
```

**SERIOUS FOR LEAN WORDING 4a. Tag of Theorem 1. The theorem speaks of a 'straight sphere', which section 1 defines as a triangulated 3-sphere; Lean has only the fan and the numbers.**

OLD:
```
*Tag: LEAN (both sentences). FOUR READERS (B340, B341, B424, B425). EXACT by three separately written programs for m ≤ 12.*
```
NEW:
```
*Tag: LEAN (both sentences, as statements about complete simplicial fans: the fan exists, and it has the stated numbers of corners and triangles. That such a fan gives a triangulated 3-sphere is on paper only). FOUR READERS (B340, B341, B424, B425). EXACT by three separately written programs for m ≤ 12.*
```

**4b. Tag of Theorem 2, the same.**

OLD:
```
*Tag: LEAN (including "one set of rays"). FOUR READERS
```
NEW:
```
*Tag: LEAN (including "one set of rays"; again for complete simplicial fans, the step to 3-spheres is on paper only). FOUR READERS
```

**4c. Tag of section 3. The complex K of the draft and Lemmas 1 to 5 are not statements in Lean; the Lean proof follows Lemmas 1 to 3 and replaces 4 and 5.**

OLD:
```
read again by two more (B424, B425); LEAN for the result (section 9).*
```
NEW:
```
read again by two more (B424, B425). In Lean only Theorems 1 and 2 are statements; their proof there follows Lemmas 1 to 3 and replaces Lemmas 4 and 5 by other steps (section 9).*
```

**4d. Status box, the same.**

OLD:
```
as statements about complete simplicial fans, with no assumption left.
```
NEW:
```
as statements about complete simplicial fans, with no assumption left. That a complete simplicial fan is the same as a triangulated 3-sphere with flat cones is a standard fact and is not in Lean.
```

**4e. Section 9. The bracket is not backed by the pages: the Lean theorem on one set of rays is about fans, and Theorem 3 uses inner steps (the border G is the same for all choices, the moved A-corners), which are not Lean statements of the project files.**

OLD:
```
- **Theorem 3 and Lemma 6** (only what they take from Theorem 2 is in Lean), **Theorems 4, 5, 6 and 7.**
```
NEW:
```
- **Theorem 3 and Lemma 6, Theorems 4, 5, 6 and 7.** None of them is a statement in Lean.
```

**5a. Section 1, heights: correct (derived again), but 0 must lie inside the shape, and the reason for 'can be made positive' is missing.**

OLD:
```
A straight sphere comes from a convex shape with corners on its rays exactly if there are numbers h_x
```
NEW:
```
A straight sphere comes from a convex shape that contains 0 in its inside and has its corners on the rays exactly if there are numbers h_x
```

**5b. The reason.**

OLD:
```
In the other direction the numbers h_x can be made positive by adding one linear function to all of them, which changes nothing in the condition.)
```
NEW:
```
In the other direction, subtract from h the average of the linear functions of all tetrahedra. This changes nothing in the condition, and all h_x become positive, because every one of these functions is at most h at every corner and some of them are smaller than h at x. Then the points x/h_x are the corners of the shape.)
```

**6. Theorem 6, tag. 'm up to 40' reads as every m; the page has m = 6, 8, 10, 12, 16, 24, 40.**

OLD:
```
EXACT for m up to 40: all places certified, all fold sets disjoint.*
```
NEW:
```
EXACT for m = 6, 8, 10, 12, 16, 24, 40: all places certified, all fold sets disjoint.*
```

**7. Section 7.3, the table is right; say to which rows the weights belong.**

OLD:
```
Multiply the seven rows by these weights:
```
NEW:
```
In the rows themselves the factor (q + 1) stays in, so every row is made of the 4 × 4 determinants. Multiply the seven rows by these weights:
```

**8. Summary: a convex shape gives a straight sphere only if its surface consists of tetrahedra.**

OLD:
```
Every convex shape gives one: look at its surface from a point inside.
```
NEW:
```
Every convex shape whose corners lie in general position gives one: look at its surface from a point inside.
```

**9a. Summary, item 4: 0 inside, and m ≥ 5.**

OLD:
```
at most V − 5 can be faces of one convex shape, whatever distances from the centre are chosen for the corners.
```
NEW:
```
at most V − 5 (for V ≥ 15) can be faces of one convex shape around the centre, whatever distances from the centre are chosen for the corners.
```

**9b. Summary: say whose the bounds and the reduction are.**

OLD:
```
It says nothing about the constant itself, which is only known to lie between 1/8 and 1/6.
```
NEW:
```
It says nothing about the constant itself. By our other addenda (also work of Claude, not checked by a human) it lies between 1/8 and 1/6, and the triangle statement would give 1/8.
```

**10. Section 11: 'What we add' is close to a claim of novelty.**

OLD:
```
What we add, as far as we know: from Pak's points
```
NEW:
```
What this text contains besides these sources (we found no earlier source, see section 12): from Pak's points
```

**11. Section 12: a near source on page P827 is not named (joining the hull of a point set to one more ray).**

OLD:
```
Theorem 1 was searched for less than Theorem 2.
```
NEW:
```
Theorem 1 was searched for less than Theorem 2. For the step "one more corner closes the fan" there is a source: Fujino and Sato, arXiv 2612.36123 (22 December 2026), Theorem 1.3, make complete simplicial fans in ℝ⁴ from tetrahedra that fill a convex shape in 3-space, with one more ray (theorem and start of the proof read; no counts there).
```

**12. Section 11: names without a reference. The LaTeX draft has them.**

OLD:
```
the upper bounds, the question on page 398 of the book, and the earlier counts of 3-spheres.
```
NEW:
```
the upper bounds, the question on page 398 of the book, and the earlier counts of 3-spheres (G. Kalai, *Many triangulated spheres*, Discrete Comput. Geom. 3 (1988), 1–14; J. Pfeifle, G. M. Ziegler, *Many triangulated 3-spheres*, Math. Ann. 330 (2004), 829–837).
```

**13. The same.**

OLD:
```
the question about triangles in 3-space that share at most a corner.
```
NEW:
```
the question about triangles in 3-space that share at most a corner (G. Károlyi, J. Solymosi, *Almost disjoint triangles in 3-space*, Discrete Comput. Geom. 28 (2002), 577–583).
```

**14. Section 8, last bracket: I derived it again; it holds.**

OLD:
```
we have a one-line argument that no second reader has checked.
```
NEW:
```
we have a one-line argument, checked by one reader (B542).
```

**15. Section 14, last line, after this reading.**

OLD:
```
This write-up itself has not yet been compared with the sources by a separate reader.
```
NEW:
```
This write-up was compared with the source pages by one reader who did not write it (B542), except pages P847, P848 and P901, which that reader could not open. B542 also computed the relations, the outer coefficients and the weights of section 7.3 again with a program of its own, and built the spheres of Theorem 1 for m = 3 to 9.
```

**16. Section 15: the archive names exist.**

OLD:
```
the programs `s1.py` to `s5.py` for Theorems 1 and 2 and the readers' folders B340, B341 (archive names to be filled in);
```
NEW:
```
`straight-v3.tgz` (the programs `s1.py` to `s5.py` for Theorems 1 and 2), `B340.tgz`, `B341.tgz` (the readers' folders);
```

## The three points asked for
- **Lean.** I read the Lean statement files on the PC (Statement.lean, Final.lean, Rays.lean in lean822-rays.tgz) and the report B362. Section 9 says exactly what they say: the definition, the four statements, the three axioms, and that fan = triangulated 3-sphere is on paper only. `sorry`, `native_decide`, `axiom` do not occur in the archive. I did not compile anything. Only the short tags elsewhere are too brief (4a to 4e).
- **Heights, section 1.** Both directions derived again: correct. Repairs 5a, 5b add the missing condition and reason.
- **Table of outer coefficients, 7.3.** Computed again by another way (the relations solved row by row from the scaled vectors, then compared with the determinants; `my7.py`): all 14 entries are right, in the right column. After S = 4 + w, q = 2S + u, 13 of the 14 have only coefficients >= 0 and a positive constant; the 14th is the one the draft names, and its extra line is right (positive from q = 10 on). The seven weighted rows add up to 0 at all ten corners; all weights are positive.

## Derived again
Section 1 (heights, common heights); Lemma 2 with the new sentence on near and far; the steps of Lemmas 1, 3 and 4 that are worded differently from the LaTeX draft; counts of corners, members, free cells, stripes; the triangles of Theorem 1 (three cases); Theorem 2 (edge test, same corners, exponent); (e) of Theorem 3; Theorem 4; Lemma 7 and Theorem 5, every line; Theorem 6 (seven folds, nine tetrahedra with their stripes, scaling map, identity, disjoint fold sets, number of places); Theorem 7 with the map D, and the converse in the last bracket.
## Own programs (exact)
`myK.py`: K of Theorem 1 built from the text for m = 3 to 9, M = 1 and 3: the sizes (V, edges, tetrahedra, members) agree with section 14, every triangle lies in two tetrahedra on opposite sides, all members are triangles of K, 15 random vectors covered once (m <= 6), all seven folds with their outer corners at 2, 4, 8, 12 places (m = 6 to 9). `my7.py`: section 7.3 and the rank. `cut.py`: finding 3 (this one with floating numbers for the cuts). The free cells in the table of section 14 were counted again by hand: right.
## Compared with the sources
P822, P823 section 3, P827 (first part), P902, P903, P922, P924 part A and the LaTeX draft: same hypotheses, constants and ranges; nothing stronger, except finding 2, which the page has as well.
## Only read
Lemma 6 (closing lemma) and parts (b) to (d) of Theorem 3, compared line by line with the LaTeX draft and P902, not derived again in full; numbers of the readers' tests in section 14.
## Not reached
P847, P848, P901 (only in the project, no tool for it here); the literature claims themselves; compiling the Lean files; the exact optimum 3m - 6; Theorem 3 by program.
## Wording rules
Work by Claude: said. No human has checked it: said. Databases not searched (MathSciNet, Google Scholar, X): named. Words "new", "novel", "first" for a result: none ("What we add" in 10). "Independent" for readers: none. Readable without our pages: yes.
