# REPORT B349 (cold reader, blitz window C), 2026-12-25
Used as given: signs (+), Theorem R, Lemma M+ (P829), E3. No author program opened. Own exact programs (fractions): code/plus.py + t1.py (traces G cell by cell; 3300 random configurations, about 17000 corners), t2.py (smallest cases, equal angles, halving count), pstar.py (exact feasibility test).

**Result: nothing false in substance. Theorem O, Theorem C, Lemma P*, Theorem P* and "LIN gives n^(3/2)" hold.** Three repairs are needed: a wrong step in the proof of Corollary O', the "-4" in D1 and D1' for tiny graphs, and equal angles in Theorem O. Two improvements: Proposition I has a two-line stronger proof, and the exponent for a weaker bound is better than plain halving gives.

| statement | verdict | how checked | repair |
|---|---|---|---|
| L1 | CORRECT | derived again, program | - |
| L2 | CORRECT | derived again | - |
| L6 (and its reading) | CORRECT | derived again, program (about 6200 f-wall, 6000 g-wall crossings) | for g, "first" means toward the steeper q |
| **Theorem O**, both versions, delta form | CORRECT AFTER REPAIR (small) | derived again, program | R1: equal angles |
| **Corollary O'**, O'' | CORRECT AFTER REPAIR | derived again, program | R2: the step W_f <= E_f + P is not proved by the reason given |
| **D1** (i), (ii) | CORRECT AFTER REPAIR | derived again, program | R3: needs at least 3 vertices |
| D1 (iii) | CORRECT AFTER REPAIR (small) | derived again, program | R4: only for cells that G visits |
| **D1'** (three drawings) | CORRECT AFTER REPAIR | derived again, program | R3 |
| D2, D3 | CORRECT | derived again; D3 also by program | - |
| **Theorem C** | CORRECT | derived again, program | - |
| **PHASE3**: LIN gives C n^(3/2) for all of (PP) | CORRECT | derived again, count by program | write out rounding (below) |
| PHASE3 drawing | CORRECT, but use the D1 version | derived again | hub paths must stay in thin strips: the sets D_x overlap |
| Lemma P*, Theorem P* | CORRECT | every step derived again; 60 exact cases | "four points" should be "five or six points" |
| Proposition I | CORRECT, much stronger is true | derived again | R5 |
| L3 | CORRECT AFTER REPAIR (small) | derived again | alpha, beta are not defined in the text; needs different angles |
| L4 | proof CORRECT; its statement is MISSING from the page | derived again from the proof | add the statement (below) |
| L5 | CORRECT | derived again (algebra) | - |
| perturbed exponents in P* | SKETCH, as marked | only read; the powers of q look right | - |

## Repairs in full
**R1 (Theorem O, equal angles).** If p, p' have the same angle, the hypothesis says nothing about them, and "the angle never increases" does not by itself stop p -> p' -> p. Add: if grad p' = c grad p with c < 1, then in L6 B = 0 and A = (1-c) det(grad p, grad q) < 0, so G crosses only from the longer to the shorter gradient. Order the pieces by (angle, then length): G only goes down in this order, so every cell is still met in one interval. For g the same. (600 cases with ties, 330 such crossings: always longer to shorter.) General position: move only the constants and the h_x, never the gradients, so that the hypothesis with ">= 0" is kept.

**R2 (Corollary O').** The text argues with the angle-rank: E_f up-steps, hence W_f <= E_f + |P|. This does not follow: one step can climb many ranks, because a piece of middle angle may appear only at a higher level (example f = min(10x+y, x+10y, x+y+100)). Up-steps of more than one rank occur often (over 1500 in my runs). A sequence of ranks 1, m, m-1, ..., 1, m, ... would break the inequality. *Correct proof:* let i(u) = number of sides of the level curve {f = u} west of the current side. An eastward crossing raises i by 1, a westward one lowers it by 1 (the two pieces are neighbours on the level curve). Otherwise i grows only when a new side appears west of G. Each piece is present for one interval of levels, so it appears at most once; pieces that vanish only lower i. As i >= 0: W_f <= E_f + |P| - 1. So |M| <= |P| + |X| - 1 + 2E_f, one better than stated. For g the same with {g = w}, w falling. The program found no violation. The comparison "D1 gives O' up to constants" stays right.

**R3 (the "-4").** E <= 2V - 4 for planar bipartite simple graphs needs V >= 3. False cases:
- |P| = |Q| = |X| = 1: one member (f = v1+v2, g = v1-v2, t = 1, h = 0); all bounds of D1 and D1' give 0.
- |P| = 2, |Q| = |X| = 1 with the second f-cell wholly East (gradients and constants (1,4;15/7), (10/7,4;-3/7), q = (1,-4;11/7), t = 1, h = 0): |X| + sum c_p = 2, bound 0, one member.

Repair: "if the graph has at least 3 vertices; otherwise at most 1 member", or use E <= 2V, which is always true. Nothing later changes. The bounds in D1' have at least 3 vertices as soon as |X| + |P|, |X| + |Q| or |P| + |Q| is at least 3.

*The rest of the drawing is sound.* Each hub has one open arc; strips beside different arcs are disjoint; a component C is the region between two graphs over an interval of heights, so it is simply connected, and its border points can be joined to a centre without crossings; every edge crosses G once, at its own point v. The same (x,C) twice means the same (p,x) twice; in the third drawing the same edge means the same (p,q). A hub with no arc is an isolated vertex and does no harm when V >= 3. I tested the stronger form (all pairs (p,x), (q,x), (p,q) met by G, only visited cells and hubs counted): it holds always when V >= 3, and equality occurs often.

**R4 (D1 (iii)).** c_p = 1 + w_p holds for cells that G visits. An unvisited cell has c_p = 1 if it is West and 0 if it is East. So in general c_p <= 1 + w_p, which is all that is used.

**R5 (Proposition I).** In signs (+) the map F = (f,g) is one-to-one on the whole plane: along a level curve of f, going east, g strictly increases (L4), so (f,g) fixes the point. Hence f(Av) = f(v) and g(Av) = g(v) for all v already force Av = v, A = I. No hubs, member or condition on pieces are needed, and A need not be linear. The second part (h_x = 0, at most two useful hubs) is right.

**L4, statement to add** (my reading of the proof): "Let G be on piece p at levels u1 < u3, let u2 = (1-l)u1 + l u3 with 0 < l < 1, let m = (1-l)v(u1) + l v(u3), and let G not be on the closed side p at level u2. Then m is on side p, and m is east of v(u2) iff g(m) > pi(u2). G does not change from one side of p to the other between u1 and u3 without entering the closed cell of p."

## Theorem C
The four image wedges at F(Z) all have the same orientation and angles < pi, so they go round exactly once (also clear from R5). For an East corner, F(Z) lies outside the convex set H, and the directions that meet H fill an arc of length at most pi; four directions with all gaps < pi cannot lie in it. For a West corner, F(Z) is inside H: one crossing per half-wall. Program: East at most 3 half-walls (5 crossings), West up to 4 half-walls with one crossing each, min(a,b) at most 2.

## PHASE3: the halving, and the exponent
- *Configurations.* At step i there are 2^(i-1) parents, 2 orders and 4 sign choices: exactly 4*2^i. Two sibling blocks are separated as in Theorem R (both C ∩ D = {0} and C ∩ -D = {0}), also at step 1, where each block is narrower than a half-turn. First take out gradient 0 (at most 2n members) and make all directions different up to sign.
- *Sizes.* Each p and each q is used in exactly 2 configurations per step, however unequal the P_s are. So step i costs C(2|P| + 2|Q| + 4*2^i |X|). |X| is paid in full each time; this sums to at most 8C*2^I |X|.
- *Rest.* Only the q's are halved evenly: at most |P|(|Q|/2^I + 1) pairs (the "+1" is missing in the text). With 2^I about n^(1/2) the total is at most C' n^(3/2). CORRECT.
- *LIN must be used with its three sizes.* With only the largest size n in the bound, step i would cost 2^i n; that also gives n^(3/2).

**If lambda_+(m) <= C m^(2-d) for all m, 0 < d <= 1**, then for (PP):
- Theorem R as it stands (K about n^(d/3)): exponent 2 - d/3.
- Plain halving: 2^I n^(2-d) + n^2/2^I, so exponent 2 - d/2.
- **Best I can prove: exponent 2 - d/(1+d).** At step i put m = n/2^i, the size of the blocks Q_s. Cut each P_s into groups of at most m pieces (Lemma S allows any partition) and X into about 2^i groups of at most m hubs (dropping hubs keeps the members of the others). This gives at most C 4^i configurations of size m, so step i costs C 4^i m^(2-d) = C n^(2-d) 2^(id). The rest is n^2/2^I + n. Take 2^I = n^(d/(1+d)). For d = 1 this is n^(3/2) again; for d = 1/2 it is 5/3 instead of 7/4.

So any fixed d > 0 in signs (+) gives "no" for (PP), as claimed.

## Lemma P* and Theorem P*
All five steps derived again with the slopes kept. (H) is used at the right places: q*2g > L > a_C in step 1, and (q^2-1)/S' > 1/s0 at the end, with S, a_B < L because s0 > 0. D >= q^(2j2)(q^2-1) needs only q^2 + 1 >= q. At the end f1 = f2 touches all points of T1 and T2: five or six points, not four. The contradiction is that f1 touches A_i', which is not a corner of T1. The case k1 = k2 is covered. The counting agrees with NOTE-F2 and uses only the Lemma. Pak's values satisfy (H).

Exact test: 60 random triples with q just above (H) are all impossible, and in 47 of them each pair alone is possible. Control without the index condition: 5 of 40 are possible, so the condition matters. With q far below (H), 40 of 40 were still impossible, so (H) may not be sharp (weak evidence).

## Not checked
The authors' tables from builder files (only that the printed bounds follow from the printed counts), the calibration at P822's rays, the "25 random triples" of the author, and the T6 remarks. L2, L4 and L5 were checked by hand only.
