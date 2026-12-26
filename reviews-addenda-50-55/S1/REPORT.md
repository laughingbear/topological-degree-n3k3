# S1: cold review of "NEW-WAYS odd edges plus one sixth" (2026-12-24)
Reader: Claude (helper S1). Everything new here is UNREVIEWED; no human has read it.

## 1. Verdict
| statement on the page | verdict |
|---|---|
| 32|d| <= 5V^2 - 19V - 4M + odd (V >= 7) | **CORRECT as written.** Derived again from the beginning; tested step by step |
| (S) 12d <= 4p + I - V + 3q/2, I <= 3M | CORRECT |
| (O) 4d <= F - V + odd/2 + 5q/2 | CORRECT |
| sum: q cancels exactly | CORRECT |
| c* <= 1/6 - eps/32 if odd <= (1/3 - eps)V^2 | CORRECT, but not the best: 1/6 - 19 eps/416 (all shapes), 1/6 - 5 eps/64 (almost all edges present) |
| 5/32 if odd = o(V^2) | CORRECT, but not the best: 63/416 = 0.15144, and 9/64 = 0.140625 if M = o(V^2) |
| near 1/6: at least about V^2/6 edges in exactly 3 tetrahedra and V^2/3 odd edges together | CORRECT; quantified in section 5 |
| section 4 item 2: hole tetrahedra with 1 or 4 positive triangles, V/3 and 2V/3 | CORRECT (order of the shares right). "No two of the second kind side by side" is true always, not only at equality |
| table of odd edges, 10 and 11 corners (10/30, 22/42; 16, 20) | CORRECT (recomputed exactly) |
| "with (O) added the numbers at 10, 11 corners do not get smaller" | right relative to P686 with Theorem 2; with (S) alone 12 of the 13,935 shapes improve from 13 to 12. With the new rows of section 4 they do get smaller |

What must be added to the page before publishing: "general position" (section 3), the pointwise proof, and that (S) and (O) are used for d >= 0.

## 2. What I derived again (nothing taken over)
- |N_v| = m_v - 3 + i_v, inner triangles m_v - 4 + 2i_v, no corner lost, hole tetrahedra only have neighbours of v as corners.
- w_v = sum c(T): a proof in five lines (the solutions of u = sum a_j x_j form a line; count the ends of an interval).
- Theorem M's identity: 4d = sum w_v - X + Y. It holds with pointwise terms: D_t(u) = 1/2 if u has exactly 1 or 3 negative coordinates in t, else 0. Then X >= 0 and Y <= q/2 are plain counts; areas and integrals are not needed. sum w_v = sum w_e - (p - q): correct.
- w_e <= (p_e - 1)/2, and <= p_e/2 - 1 for p_e even: correct, also for p_e = 0. Not strict further.
- p_e odd implies k_e odd or q_e odd; the second for at most 6q edges: correct.
- I <= 3M for V >= 7: correct. V >= 7 is used only to have a fifth other corner.
- d < 0: a reflection exchanges p and q; the final line has neither. Correct.
Full text: PROOF.md.

## 3. General position, exact wording
Needed in the proof: no 5 corners of P in a hyperplane; any four of the vectors C_v independent (not only the four of a surface tetrahedron, because inner triangles of the hole are used); u off all planes spanned by three C's. For the theorem none of this is a restriction: P simplicial and 0 not in the image suffice, since both can be moved a little without changing K or d.

## 4. Sharper results (PROOF.md, all steps proved; UNREVIEWED)
Six rows, d >= 0, E4 = number of edges in exactly 4 tetrahedra:
- (S) 12d <= 4F + I - V - 5q/2 [old]
- (T) 4d <= E - 2V + I + E3 + q/2 [old, P686 Theorem 2; proof written out, case n_0 = 1 added]
- (O) 4d <= E - 2V + Odd/2 + 5q/2 [old]
- **(Z) 4d <= E - 2V + I + Odd/2 + q/2** [new; only parity of the number of inner sides of a fan, no winding numbers]
- **(Fa) 12d <= 4F + I - V - E4 + 7q/2** and **(Fb) 12d <= 4F + 2I - V - E4 + 3q/2** [new]

Theorem 1 (all shapes, V >= 7, all maps):
- 12|d| <= 2V^2 - 7V - M
- 56|d| <= 9V^2 - 33V + 2 E3
- 64|d| <= 9V^2 - 39V + 18M + 5 min(2 E3, Odd)
- 32|d| <= 5V^2 - 19V - 4M + Odd (the page)
- **416|d| <= 63V^2 - 249V + 19 Odd**
- **144|d| <= 24V^2 - 84V - 12M - 5 E4**, 192|d| <= 32V^2 - 112V + 14M - 10 E4

Best constants from these rows:
| condition | any M | M = o(V^2) |
|---|---|---|
| none | 1/6 | 1/6 |
| all edges even, or Odd = o(V^2) | 63/416 = 0.1514 | 9/64 = 0.1406 |
| no edges in exactly 3 tetrahedra, or E3 = o(V^2) | 9/56 = 0.1607 | 9/64 |
| the same and q = o(V^2): even / no degree 3 | 1/8 / 9/56 | 1/8 / 1/8 |
| all edges odd | 1/6 (no gain) | 1/6 |
True values in the even and E3 lines: at least 1/8 (cyclic shapes have E3 <= V, Odd <= 2V, M = 0).

**Is the list of rows complete?** FLOAT evidence, not proved: a linear program with all 35 types of hole tetrahedra, and all possible fans at an edge (degree up to 9 plus a free remainder, at most 4 negative tetrahedra and 2 new edges per fan) gives exactly the minimum of the six rows and Theorem M in 229 of 229 random cases (complete.py). So, as far as this evidence goes, pure counting at one corner at a time cannot give more. In particular 1/6 itself does not move by counting; a pattern with d = V^2/6 satisfies all rows. Euler counts at the corners and "every corner picture is a stacked sphere" are already contained in the program (the fan and tree counts). A better general constant needs links between different corners, or convexity of the shape.

Correction to the scope of P686 section 5: the open statement on edges in exactly 3 tetrahedra is made there for shapes with almost all edges. By 56|d| <= 9V^2 - 33V + 2 E3 it works for all shapes: E3 <= (1/6 - eps)V^2 gives c* <= 1/6 - eps/28.

## 5. Near 1/6, in numbers
d >= (1/6 - delta)V^2 forces (V large): M <= 12 delta V^2; q <= 4.8 delta V^2; E3 >= (1/6 - 28 delta)V^2; Odd >= (1/3 - 21.9 delta)V^2; **new: at most 28.8 delta V^2 edges in exactly 4 tetrahedra.** So three targets for round 15: few edges of degree 3, a fixed share of even edges beyond one third of all, or any fixed share of edges of degree 4. In the known extremal family (cyclic) almost all edges have degree 4; near 1/6 almost none may.

## 6. Tests (own programs; exact integers)
Every lemma, weight inequality and final line is a separate check (steps.cpp 29 kinds, steps2.cpp 55 kinds). 17 runs, 17.3 million maps, **0 failures**.
| shapes | maps |
|---|---|
| all 431 with 10 corners, all edges | 3.5 million, climbing on d, on the slack of the sum, of the E4 row |
| all 13,935 with 11 corners | 1.1 million random; 500 and 1,394 of them climbing, 2.3 million |
| 1,169 random shapes, 7 to 13 corners, 1,081 with missing edges | 10.3 million |
| 600-cell with corners moved a little (3 times; I = 895, 883, 897), map of degree 191 | all checks hold; slack of 4d in (O) 76, slack of the page's 16d line 959, 947, 961 |
| cyclic, V = 9 to 21, alternating map (d = 6, 6, 10, 15, 21, 28, 45) | all hold; slack of 8d in (Z), (T), (O) is V - 3 for odd V |
Smallest slacks on the random shapes: 24d in (S) 15, 8d in (T), (O), (Z) 4, page's 32d line 30.
Control: one orientation sign changed on purpose gives 88,644 failures, so the checks see errors.
Bounds on d from all rows with whole numbers p, q: 10 corners 8 (3 shapes), 9 (314), 10 (114); before (P686 with Theorem 2, or with (O) added) 9 (203), 10 (228). 11 corners 12 (13,717), 13 (218); before 12 (13,370), 13 (565).

## 7. Errors
- On the page: no mathematical error found.
- My own: the first version of lp.py searched in the wrong direction when adding fans and gave too small values (for example 19/128 for even edges). A separate search for the weights did not confirm it; error found and repaired; all numbers here are from the repaired program. Nothing in PROOF.md rests on the program.

## 8. Not checked
- No new literature search for (Z), (Fa), (Fb) or the constants 63/416, 9/64. Do not write "new" in a paper without one; "we have not found" also needs the search first.
- Lean: nothing done. (S), (T), (Z), (Fb) need only signs and counting, so they fit the existing form of P687; (O) and (Fa) need the winding numbers at edges, in the elementary form of Lemma 4.
- Completeness of the rows is FLOAT evidence for degrees up to 9.
- P649 / B126 were read only for the wording of the old odd-edge form; Theorem M's published note was not re-read beyond the page n4-bounds.

## 9. Wording that is safe tonight
"For every simplicial convex 4-polytope with V >= 7 vertices and every vertex map avoiding the origin, 32|deg| <= 5V^2 - 19V - 4M + Odd. (Computer-assisted research; proof checked by a second AI reader and by exact tests, not by a human.)" The sharper theorem should be read by one more independent reader before it goes out.

## 10. Files (folder /home/claude/new-ways/second/S1)
PROOF.md (complete proof text), shapes.py, steps.cpp, steps2.cpp, big.py (tests), tests1.txt, tests2.txt, lp.py, complete.py, rows2.py, rows3.py, dualh.py, dualh2.py (linear program), lists.py (tables), NOTES.md. (rows.py: first exploration.)
