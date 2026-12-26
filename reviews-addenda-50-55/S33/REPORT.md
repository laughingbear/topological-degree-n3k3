# S33 REPORT (2026-12-24): cold review of S30/REPORT.md sections 1, 2 and the identities of section 3
Reader S33 (AI, Claude). I wrote none of S30. I derived every proof again by hand before testing (NOTES.md step 2).
Tests: my own program rev33.py. Its signs are exact (Bareiss integer determinants, or the chirotopes I was given). Nothing is running.
Setting as in S30: convex P in R^4, general position, all edges, V >= 7; N_v hole, tau_v its dual tree, k_vs edge degree.

## 1. Verdicts
| statement | verdict |
|---|---|
| L0 (hole = 4-sets with v alone on one side) | CORRECT. Wording: S30 writes "vertex figure Q_v" (and Q_s in L5), but THEOREM/ADDENDUM use Q_v = conv(P - v). Rename it, e.g. VF_v |
| L0 remarks (stacked, tau_v = stacking tree: nodes = K4's of L_v, edges = separating triangles) | CORRECT (this rests on Perles, as background). Tested: nodes = K4's and edges = non-face 3-cycles at all 5,806 corners |
| L2(a) every triangle of K in exactly two 1-facets | CORRECT. In angle order the 1-facets are i = 2 and i = V-4. These differ because V >= 7 |
| L2(b) no inner triangle of a hole is in K | CORRECT (otherwise 4 or 3 facets of the 3-sphere bd conv(P-v) would meet at F) |
| L1 degree = number of faces not in K | CORRECT. "Does not depend on v" adds nothing, because a 1-facet has only one apex |
| L5 (D_v(s), induced subtree, hole in the vertex figure at s, claw iff internal triangle) | CORRECT. Wording: "is a claw centre" should be "can be a claw centre (its three faces at s are inner)". The triangulation part is ADDENDUM Prop. 7, first lines |
| L3 complementarity, union is a 2-sphere | CORRECT. This is ADDENDUM Lemma 6 / Prop. 7 (there without Perles). Cite it. Union: a common triangle would carry a common diagonal (k >= 4), so the union is a 2-sphere |
| L4 (hole of v in P - w; |R_vw| = k_vw - 3; symmetry) | CORRECT |
| L4 ball statement (S30: "EXACT only") | PROVED already: R_vw is exactly W of ADDENDUM sect. 9 (facets of conv(P-v-w) seen from both v and w). Prop. 7 there gives a stacked 3-ball with k-3 tetrahedra, bounded by D_v(w)+D_w(v), with all edges on that sphere (Lemma 5(c)). I re-derived Prop. 7. Repair R2 |
| L6 r(F) <= 2 | CORRECT after a small repair (R1). One step was missing: why {e1,e2,e3} spans the plane positively |
| L6 r = 2 for the link of a degree-3 edge | CORRECT. It uses S29's leaf lemma; abc is not in L_v, otherwise the link of v would close up with 4 corners |
| L6 converse (S30: "EXACT only"): r(F) = 2 only for such links | PROVED here (sect. 2, UNREVIEWED). So #{F : r = 2} = E3 and V(V-5) = 2E3 + #{r = 1} are PROVED |
| Prop. 2' beta(v) >= (V+1-3l_v+3n_4)/2; B >= V(V+1)/2 - 3E3 + (3/2)A_4 | CORRECT (re-derived). n_4 = number of degree-4 nodes (by L1); A_4 = a_0 |
| "claw-shaped corner needs": m' >= (V-5-2b)/3, k_vs >= 6, l_v >= (V+1-2b)/3 + n_4, E3 >= V^2/6 - B/3 - O(V) | CORRECT. Sharper form: E3 >= V(V+1)/6 - B/3 + A_4/2 |
| a_0+a_1+a_2+a_3 = V(V-4) | CORRECT (a_4 = 0: no node is isolated) |
| a_1+2a_2+3a_3 = 2V(V-3) | CORRECT (sum of |L_v| = V(2V-6), or L2(a) with 4F) |
| a_3 = 2E3 = 2V + a_1 + 2a_0 | CORRECT. Wording: "= 2V + a_1 + 2a_0" follows from the first two identities (node count minus half the degree sum). "a_3 = 2E3" does not follow from them: it is the leaf lemma. So there are three independent facts, not two |
| sum_s (k_vs - 6) = -12 | CORRECT (degree sum of the 2-sphere L_v with V-1 corners) |
| sum_s int(D_v(s)) = n_3(v) + 4n_4(v) | CORRECT (a degree-4 node is internal at all 4 corners; a degree-3 node only at the corner opposite its border face) |
| int(D) <= (k-4)/2 | WRONG for k = 3 (int = 0 > -1/2). CORRECT for k >= 4 (e_2 = e_0 + 2, e_1 = k - 4 - 2e_0). Repair R3 |

No error affects any conclusion of S30. The two "EXACT only" statements are now proved: one by Prop. 7, one by the proof below.

## 2. Repairs and additions (full text)
R1 (in L6, before "-x lies inside"): "The whole set S of projected vectors spans the plane positively. By Caratheodory, and
since no two vectors lie on a line through 0, S contains a 3-subset that spans the plane positively. Each e_i lies in every
positively spanning subset, so this 3-subset is {e1, e2, e3}. Hence the three cones cone(e_i, e_j) cover the plane, and -x
(on no ray e_i) lies in the interior of one of them."
R2 (replaces "EXACT only (not proved): R_vw is a stacked ball ..."): "R_vw is the set W of ADDENDUM sect. 9 for the edge vw.
By ADDENDUM Prop. 7, for k_vw >= 4 it is a stacked 3-ball with k_vw - 3 tetrahedra. Its boundary is D_v(w) + D_w(v), and it
has no inner edges or corners. For k_vw = 3 it is empty."
R3: "int(D) <= (k-4)/2 for k >= 4; int(D) = 0 for k = 3." (Equivalently int(D) <= max(0, (k-4)/2).)
R4 (in sect. 1 and 5, the converse of L6): replace "EXACT only" by "PROVED (S33)", with this proof:
**Converse of L6.** If r(F) = 2, then F is the link of a degree-3 edge.
*Proof.* F = abc is not in K (L6: r = 0 on K). Project along aff(F) as in L6, getting the set S of vectors. Let the two holes be
N_z and N_y. S - z lies in an open half-plane. Let x1, x2 be its two extreme vectors. S spans positively, so -p_z lies inside
cone(x1, x2). The facets of conv(P - z) at F are F + x1 and F + x2, and they lie in N_z (F is not in K). If y were neither x1 nor x2,
then {x1, x2, p_z} would span positively without p_y, which contradicts r(F) = 2 at y. So F + y is in N_z. In the same way F + z is in N_y.
So F is a triangle of D_z(y) and of D_y(z). Both triangulate the polygon link(yz) without inner corners (Prop. 7). If
k_yz >= 4, F has an edge that is not a polygon edge. That edge is a diagonal of both triangulations, which contradicts L3 (ADDENDUM Lemma 6).
So k_yz = 3 and link(yz) = F. QED
Together with r <= 2: different degree-3 edges have different links (four holes would contain F), so #{F : r(F) = 2} = E3.
Summing the V - 5 inner triangles over all V holes gives V(V-5) = 2E3 + #{F : r(F) = 1}.
Wording: L3 and the converse could be stated without Perles by citing ADDENDUM Lemma 6 and Prop. 7. Prop. 7 itself uses Alexander's theorem.

## 3. Tests (EXACT; rev33.py; per-test counts in totals.txt)
Shapes: all 431 with 10 corners; 122 with 11 corners (every 200th from index 0 and from index 101, plus shapes 57 and 6228);
cyclic V = 12..17 and 19; S28's grown chirotopes g6228_V14, g6228_V17, g57_V17 (E3 = 25..35). In all, 563 shapes and
1,233,581 single checks, with 0 failures. Two control checks (r <= 1; beta >= Prop. 2' bound + 3) fail 7,498 and 4,751 times.
| statement tested | checks |
|---|---|
| L0: hole = 1-facets with apex v (computed as facets of conv(P - v) not in K); |N_v| = V - 4 | 5,806 corners |
| L2(a) / L2(b) / L1 | 42,858 / 31,246 / 37,052 |
| trees: V-5 inner triangles, connected, no inner edges, border = L_v, leaves = l_v, nodes = K4's, edges = separating triangles | 5,806 corners each |
| L5: triangulation of the polygon; induced subtree with k-3 edges; claw iff internal | 54,470 / 54,470 / 148,208 |
| L5: D_v(s) = hole of q_v in the vertex figure at s, by a separate formula (radial projection from s; inscribed shapes only) | 52,210 |
| L3: no common diagonal; vxy in K and sxy not (both ways); union is a 2-sphere | 27,235 / 93,738 / 19,737 |
| L4: hole of v in P - w recomputed in P - w; |R_vw| = k - 3; symmetry | 54,470 / 54,470 / 27,235 |
| L4 ball: boundary mod 2 = D_v(w)+D_w(v); all edges on that sphere; dual graph a tree with k-4 inner triangles | 19,737 each |
| L6: r <= 2; r = 2 iff link of a degree-3 edge; r = 0 on K; links distinct; V(V-5) = 2E3 + #{r=1} | 77,108 / 77,108 / 42,858 / 7,498 / 563 |
| Prop. 2' per corner (beta by my own tree DP); beta = -(V-5) mod 3; B >= V(V+1)/2 - 3E3 + 1.5 A_4 | 5,806 / 5,806 / 563 |
| a_4 = 0, the three a-identities, sum (k-6) = -12, sum int = n_3 + 4n_4, int <= (k-4)/2 (k >= 4) | 563 / 563 / 5,806 / 5,806 / 39,474 |
| int <= (k-4)/2 at k = 3 | false in all 14,996 cases (int = 0), as expected |
Further numbers: B ranges over 19..40 at V = 10 and 24..33 in my n11 sample. Cyclic: B = 52, 84 at V = 13, 14 (V(V-5)/2 for odd V,
V(V-2)/2 for even V, as S29 found). E3 = V for cyclic shapes.

## 4. Safe wording
"For a neighbourly simplicial 4-polytope in general position, every hole tree has V - 4 nodes. A node has degree equal to the
number of its triangles that are not faces. Every non-face triangle is inner in at most two holes, and in exactly two iff it is
the link of a degree-3 edge. Consequently V(V-5) = 2E3 + #{triangles inner in exactly one hole}, and
B(K) >= V(V+1)/2 - 3E3 + (3/2)A_4." Status: PROVED by AI, reviewed once (S33), no human check. The main question
(B >= eps V^2) is still open, as S30 says.

## 5. Not checked / limits
- Read but not re-derived: Perles (stacked links), Alexander's theorem in Prop. 7, the definition of beta (S28/S29).
- I did not check S30 sect. 3 beyond the listed identities: the "factor 3 of room" remark, the leaf-neighbour counts (301 of
  5,455), the heredity remark, sect. 4 data, or the S5/S13 sphere claims.
- Coordinator's note: P695 and P696 were not readable here. I have no project-read tool, and there is no local copy in pages/.
  So I could not check how L4 and L6 overlap with them ("shadow picture of degree-3 edges, heredity"). The obvious overlap is that
  L6's E3 count and P695's identities both count degree-3 edges by their link triangles. Someone with access should compare them and give credit.
- My n11 sample has E3 <= 19. Only 3 shapes with E3 above 20 were tested (the grown ones).
