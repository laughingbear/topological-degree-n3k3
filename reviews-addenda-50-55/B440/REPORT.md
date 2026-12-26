# B440. Cold reading of P922 (circle lemma, broken folds, busy edges)
2026-12-25, Opus 5.6. Read only: TASK.md, CLAIMS.md, P822.md. All programs are my own, written from the text, exact arithmetic. No human has read this.

| item | verdict |
|---|---|
| Lemma 1 (circle lemma) | CORRECT AFTER REPAIR (two repairs of wording, proof sound) |
| Theorem 2 (broken folds) | CORRECT |
| Lemma 3 (busy edges) | CORRECT; the heading "It is more than the wall" says too much |

## 1. Lemma 1: CORRECT AFTER REPAIR (wording only)
**Derived again, both directions.**
- Heights <=> y1, y2, y3 with (y_i - y_j)(p) > 0 on corners of T_i that are not in T_j, and = 0 on shared ones: right.
- Circle => no heights: right. A cone point has only one set of weights (independent rays), so "uses a corner with positive weight" is well defined.
- No heights => circle: right. The coefficient of y_i gives sum_j (u_ij - u_ji) = 0, so w12 = w23 = w31 = v, with x1 = u12, z2 = u21, x2 = u23, z3 = u32, x3 = u31, z1 = u13.
- **Shared corners:** putting a positive total into (i,j) and a negative one, sign changed, into (j,i) is allowed, because the shared corner is a corner of both triangles.
- **Non-triviality, and cancelling between u_ij and u_ji:** no gap. All six vectors u_ij stand in the three differences, each exactly once. A non-shared corner in u_ij is a corner of T_i and not of T_j, so it cannot occur in u_ji. The condition in the statement is exactly what the proof gives. The "if it is one of ..." in the proof is always true and can go.

**Repairs.**
1. The setting says "y_t < h at every corner of the other triangles". Read literally this contradicts y_t = h at a shared corner. Write: "at every corner of the other triangles that is not a corner of t".
2. "In words" leaves out v = 0. This case is allowed and needed: v = 0 with a non-shared corner of positive weight means that two of the triangles cross (x1 = z2 is in both cones). Add "or v = 0: two of the triangles cross".

**Simplification.** "For one of the two cyclic orders" is not needed: v for one order gives -v for the other. A circle in one order is a circle in both.
**Remarks (a), (b), (c):** right (derived again). In (b) the opposite direction holds too, with the same non-triviality condition.
**Check (`r_circ.py`, z3, exact):** 1250 random triples (rays in 4-space and points in 3-space, small numbers with many touching and crossing cases, most with shared corners), 236 triples of members and 160 triples of any triangles of P822 spheres, m = 4 to 7. Heights exist <=> no circle in every case; both cyclic orders always agree. 468 triples had a circle; 15 of them are triples of members of P822 spheres.

## 2. Theorem 2: CORRECT
**Derived again by hand.**
- (1) All nine tetrahedra from the cell numbers and Lemmas 1 and 2 of P822, and the outer corners of the seven folds. With 2 <= j <= m-3, 1 <= k <= m-4 the only cell that can be missing is the one left of B-1 B0 C0 at k = 1; that border is far. ("And for others" in the text is empty.)
- (2) The normal form, including A' = (0,0,1,q^-4) and 4 <= S <= q/2. Linear maps and positive scaling of rays (heights scaled along) keep folds and their bending.
- (4) f1, f5, f6, f7 fix the place; f2, f3, f4 have b - c - a = 2, 0, 1. Disjoint. The number of places is floor((m-4)^2/2): for odd m - 4 the corner place (2,1) has the wrong colour, so it is the floor. With V = 3m this is V^2/18 - O(V).
- "Comes from a convex shape <=> some heights bend all folds the right way" is right. (Heights can be made positive by adding a linear function, because the cones fill everything.)

**By computer algebra (`r_sym.py`).**
- With the plain 4 x 4 determinants of the normal form as coefficients, the seven listed weights cancel identically in S and q, in all columns. At S = 5, q = 28 the space of cancelling weights has dimension 1 and is spanned by them.
- With S = 4 + w, q = 2S + u every factor (D0, D5, D1, D2, G, N, the three long brackets, and q^2 - 5q + 5 - S(q-1)) has only positive coefficients and a positive constant term.
- All 14 outer coefficients are positive. 13 follow by the same substitution. The one at f7, q^3(q+1)(q^2 - 6q + 6 - S(q-1)), does need q >= 10 as said, and the stated lower bound is right.

**On the spheres themselves (`r_sph.py`, whole numbers).** Sphere built from sections 2 to 4 of P822, near and far tested directly, folds and outer corners read from the sphere. (m, M) = (6,1), (6,2), (7,1), (7,5), (8,2), (9,1), (9,3), (10,2), (11,1), (12,1), (12,9), (13,2), (16,1), (17,2), (24,1): 2, 2, 4, 4, 8, 12, 12, 18, 24, 32, 32, 40, 72, 84, 200 places. At every place the seven outer pairs are as stated, the cancelling space has dimension 1 and all its signs agree; all folds of different places are different.

**A small gain, not in the text.** The seven folds use only 10 corners (B_(j+1) does not occur), so they are 7 relations in a space of dimension 10 - 4 = 6 and are dependent wherever the corners lie. As all weights and outer coefficients are strictly positive, the bound stays true when the corners are moved a little (how little depends on m). Tested at m = 6 (`r_pert.py`): still one cancelling relation, all signs equal.

**Not checked:** the numbers "at most 15, 33, 56, 77, 113" (they need the heights that were found). The proof does not use them. That P822's K is a straight sphere I only read; my program checks that all tetrahedra turn positively and that every triangle lies in exactly two.

## 3. Lemma 3: CORRECT
**Derived again.**
- At most kV busy edges. All but at most U_k tetrahedra have at each of their four corners a busy edge.
- Edges that reach all four corners of a tetrahedron contain two opposite edges or the three edges at one corner: right.
- Three edges at h: abc is a triangle of the picture of h, a triangulated sphere, with corners among the d_h busy neighbours. At most 2d_h - 4 such triangles for d_h >= 3 (also if that part of the graph is not connected), none for d_h < 3. Here d_h can be larger than k, because an edge can be busy from its other end; the proof allows for this, since the d_h add up to twice the number of busy edges. Total at most 4kV.
- The others have two opposite busy edges; if such a tetrahedron is in N_D, one of the two has degree < D: at most (D-1)kV of them.
- Ties among the busiest edges may be broken in any way.
- (BUSY) => N_D = o(V^2) for every fixed D: for each delta, N_D/V^2 <= delta + (4k + Dk)/V with k = k(delta). Right, and uniform over all convex shapes.

**Long edges:** right. At least F - cV^2/2 >= F/2 tetrahedra contain a busy edge and there are at most kV such edges, so some edge has degree at least cV/(2k), k = k(c/2).
**Wording.** What is shown: (BUSY) implies the wall and implies the long-edge statement. That it is strictly more is not shown. Better heading: "It also contains the open long-edge statement".
**Only read, not checkable in this folder:** (JOIN) <=> (LOW*) (P860), and that the long-edge statement (P743) is not known to follow from (LOW*).
**Check (`r_busy.py`, exact):** the inequality, the bound 4kV for the three-edges case, and the bound kV hold for P822 spheres (m = 4, 6, 8, 12), cyclic shapes (8, 14, 24 corners) and 12 random spheres (up to 45 corners), k = 1, 2, 3, 5, 8, all D < V.

Programs in this folder: `r_sym.py`, `r_sph.py`, `r_circ.py`, `r_pert.py`, `r_busy.py`.
