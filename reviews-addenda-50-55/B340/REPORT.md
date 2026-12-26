# B340: cold review of P822 (convex geometry, window C)
**Verdict: Theorem 1 CORRECT. Theorem 2 CORRECT. Lemmas 1 to 5 CORRECT. No gap found; five small wording repairs (below).**

## Statement by statement
| Statement | Verdict | What I did |
|---|---|---|
| Turning of all cells (sec. 2) | CORRECT | derived again; determinant formula checked with symbols |
| Lemma 1 | CORRECT | F and G expanded with symbols, they agree; every inequality redone, also at C_0, B_0; all signs computed, m = 3..7, M = 1, 2 |
| Lemma 2 | CORRECT | all residues redone for both rules, all four board sides; the near sets found from determinants equal the list in (c), (d) in every complex built |
| Lemma 3, G1 to G3 | CORRECT | the three formulas for F(p), G(p) derived again |
| Lemma 3, G4 | CORRECT | derived again (details below) |
| Lemma 4 | CORRECT | derived again; exact list of the triangles of G whose cone + Rp holds B_1 + C_1 is {B_1B_2C_1, B_1C_1C_2}, m = 3..9, both rules |
| Lemma 5 | CORRECT | derived again |
| Theorem 1 | CORRECT | counts, stripes, members, exception (m,1) for m odd derived again; exact m = 2..12 |
| Theorem 2 | CORRECT | (N²-1)/3, V <= 8m/3+3, the edge B_jC_(k+1), the constant 3/64 derived again; exact m = 3..13 |

## The points pressed on
- **Rule 3 at the ends.** The only dangerous cells are switch cells at the border. Left side needs i <= e: broken only by e+1 at k = 1, and that needs j = 1, e = 0, no switch cell. Bottom needs i >= e-1: broken only by e-2 at j = 1, which the rule excludes. Top: a switched cell with j = m-1 would be near with e = i-1; it is not free, and j = 1 = m-1 needs m = 2. Right: only j = 1 is switched; its stripe is then e+1, so it is far there.
- **G4.** N_i is one triangle, or a fan of two from C_m. Right parts need i < 0, top parts i >= 0, so no stripe has both. Seen from A_i, "p*r turns like N_i for every border edge r" is the same as "p is strictly inside each border line"; the text checks every border line (two outer segments, and one or two lines B_lB_(l+1); on top all three sides). For rule 3 both triangles of the fan are really in stripe i (number i+2 on the right side is never switched except at j = 1, and then that cell leaves the stripe and number i+1 would need j = 0). The fan's top index is j' = m+i+2 <= m-1.
- **Lemma 4.** B_1 + C_1 has s = 0 because P_1 = R_1. No triangle of G4 has the edge B_1C_1, since each border edge of N_i has C_m or B_m. The two triangles lie on opposite sides because the shared edge cancels in ∂G = 0 and both turn positively around p.
- **Lemma 5.** The degree argument is complete: links in a cycle are cycles, positive turning gives local degree >= 1, and x, y are never in one tetrahedron because each tetrahedron maps one-to-one. It needs coefficient 1 on every tetrahedron: true, G1 to G4 have no common triangles, and different A_i keep the others apart. It also shows that K is a true sphere, with no separate link check.
- **Different switches.** Unswitched: all four cells at B_jC_(k+1) are in stripe e-2, the edge is inside the stripe and in no triangle of ∂S. Edges of K without A_i and o all lie on some ∂S. So the edge is in K exactly when switched. The corner set does not depend on the switches. Division by V! costs only 2^(O(V log V)).

## Own exact program (`chk.py`, `lem.py`; whole numbers, written from the text; author's programs not opened)
For each complex: K closed; all coefficients ±1; all cones turn positively; each triangle in 2 tetrahedra; edge links one circle; corner links connected with Euler number 2; one random vector inside every cone (a sample of 60 cones for larger m) and 300 random directions of very different sizes, each covered exactly once.
- Rule 2, m = 2..12 (M = 1) and m = 2..6 (M = 3): V = 3m, members = floor(m²/2), no common edge. V, E, number of tetrahedra and members agree with the page's table for m = 3..12.
- Rule 3, m = 3..11 with no / all / random switches, m = 12, 13 random (V = 35, 33 free switches at m = 13): all pass; edge B_jC_(k+1) present exactly when switched.
- All switch choices, m = 6, 7, 8: 8, 32, 256 choices give 8, 32, 256 different complexes on the same corners. A count that ignores names already separates all of them.

## Is it the same object as in Nevo, Santos, Wilson?
Yes. I read their definition (arXiv 1408.3501, introduction): a geodesic, also called star-convex, sphere is a simplicial complex that can be realised as a complete simplicial fan. K is exactly that. Their Theorem 1.5 has exponent of order n^(3/2) for 3-spheres; Lemma 1.6 with d = 3 has upper order n². So Theorem 2 improves Theorem 1.5 and, with their upper bound, gives log g_3(n) of order exactly n².
- It does **not** answer their question whether log g_d / log s_d tends to zero: for all 3-spheres the known upper order is n² log n.
- It is also not a statement about triangulations of a point set in 3-space (their Corollary 4.11), because o lies opposite to p. It does give one fixed set of V vectors in 4-space with at least 2^((3/64 - o(1))V²) complete fans.
- Search: titles of the 29 papers citing them in OpenAlex, two web searches, one alphaXiv search: no later improvement seen. Titles and hit lists only, so this is not proof that it is new.

## Repairs (wording only)
1. Sec. 9: "F" in the lists (V, E, F, members) is the number of **tetrahedra**. The number of triangles is twice that (m = 3: 44, not 22). Say so.
2. Title "for every size": Theorem 1 is for V = 3m. For other sizes, added corners give floor(floor(V/3)²/2), that is V²/18 - O(V).
3. Theorem 2, sizes in between: add "the old complex comes back by deleting the new, named corners, so different labelled complexes stay different; at most a bounded number of corners is added".
4. Lemma 5: add "x and y lie in no common tetrahedron, since each one maps one-to-one", so the two covers use different tetrahedra.
5. Theorem 2: say that the corner set is the same for all switches.

## Only read, not checked
Sec. 8 (what it means for LOW*, NB, R84, Theorem C, S3), and the credit to Pak, hexagon:2612.06757. From Theorem 1 alone it does follow that a V²/18 count is possible for complete simplicial fans.
