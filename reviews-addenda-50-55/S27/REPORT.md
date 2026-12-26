# S27 REPORT (2026-12-24): cold review of S25/REPORT.md
Reader S27 (AI, Claude). I wrote none of S25's text. Every step listed below was derived again by hand (NOTES.md steps 1-5).
Tests: own programs s27geo.py, s27an.py, s27run.py, s27df.py, s27df2.py, s27dict.py, s27thin.py (integers only; Bareiss
determinants; points as (1, x) rows from Firsching's exact coordinates; boundary rule for faces). S25's programs not used.
Words as in THEOREM.md, IDENTITIES.md, IDENTITY-E-F.md, P692. All edges present throughout (M = I = 0, |N_v| = V - 4).

## 1. Verdicts
| # | statement (S25 section) | verdict |
|---|---|---|
| 1a | (PC) 3N1(v) - def_v - q_v = 3D - 3q/2 - 2V + 7, every corner, all edges, V >= 6, every map in general position (1) | CORRECT |
| 1b | N1(v) = (3D - 3q/2 - 2V + 7 + def_v + q_v)/3, N1'(v) = (3D - 3q/2 - V + 2 + 2q_v - def_v)/3, w_v = (2V - 7 - q_v - def_v)/3 | CORRECT |
| 1c | summing (PC) with (E4) gives identity (1) of IDENTITIES with M = I = 0 | CORRECT |
| 1d | Corollary A1 (one-corner form near 1/6), Remark A2 | CORRECT (A2: "only n in {1,3} break" needs q = 0) |
| 2 | Prop. A3: (x1 + x3)(v,u) = (x1 + x3)(u,v), every edge, every map | CORRECT |
| 3a | def-free hole (q_v = 0, def_v = 0): full/thin split, 3#thin = V - 5, w_v = #full = (2V-7)/3 (2(i)) | CORRECT |
| 3b | at least (V+1)/3 + n_in edges of degree 3 at v (2(ii)) | CORRECT |
| 3c | x1(v,u) = 0, x3(v,u) = #thin T with special corner u; special corner u => k_vu >= 6; even k_vu => x3 >= 1; no degree-4 edge at v (2(iii)) | CORRECT |
| 3d | both ends def-free: x3(v,u) = x3(u,v) (2(iv)) | CORRECT |
| 3e | Corollary B: E4 = 0, Even <= V(V-5)/6, Odd >= V(V+1)/3, E3 >= V(V+1)/6, 4d + D = V(2V-7)/3 (i.e. 12d = 2V^2 - 7V - 3D), D >= (2V-7)/3, d <= (V-1)(2V-7)/12; at D = (2V-7)/3: N1 = 0, N1' = Ne = (V-5)/3 | CORRECT |
| 3f | section 0 phrase "thin tetrahedra only on edges of degree >= 6" | GAP (wording): true for the SPECIAL corner only |
| 4 | tightness: (S)+Cor 4 equality iff sum def = 0 (q = 0); (T)+Cor 4 equality iff E3 = V(V+1)/6 iff n_in = 0 and no full T with >= 3 inner triangles at every corner; (O)+Cor 4 equality iff Odd = V(V+1)/3 iff x3(v,u) = [k_vu even] for all edges; Cor. of Thm E equality iff N1 = 0 | CORRECT |
| 5a | lambda_{q_k} = chi(Q)(-1)^k phi(Q - q_k), circuit c_k = (-1)^k phi(Q - q_k), so lambda_x = chi(Q) sign c_x | CORRECT |
| 5b | "pattern (5) iff the five vectors of Q are positively dependent" | WRONG as stated; repair below |
| 5c | "pattern (1) with special corner x iff C_x lies in the open cone of the other four" | WRONG as stated; repair below |
| 5d | "a thin T at v with special x puts C_x in the cone of v + (T - x)" | GAP: needs lambda_v < 0 |
| 5e | leaf 5-set vyabc of a degree-3 edge is of pattern (5) from both ends | CORRECT under q_v = q_y = 0 and def = 0 of both leaf tetrahedra (true in Cor. B) |

## 2. Key derivations (full text in NOTES.md)
- Side rule (used by S25, only read there): for T in N_v, the triangle opposite y, oriented as T induces it, gives v+x the orientation it
  has in the boundary of v+T, so its sign from C_v is lambda_y. Hence z(T) = 4 - a(T), and sum over N_v of z = (V - 5) + q_v.
  Then def_v = (3V - 11 - q_v) - (V - 4) - 3w_v = 2V - 7 - q_v - 3w_v; (E1) and A_1 = D - q/2 give (PC); (E2) with
  P_v = 2V - 6 - 2q_v gives N1'. Consistency: for q = 0, N1(v) + N1'(v) = 2D - V + 3 = Ne, the count of IDENTITIES Cor. 3(ii).
- A3: Lemma 4(e) with i_vu = 0 gives x1 + x3 = p_e - 1 - 2w_e; p_e and the edge winding w_e (in R^4/(C_v, C_u)) belong to the edge.
- 2(ii) equality: a degree-3 edge vu has a one-triangle fan, i.e. a T whose three triangles at u are border triangles; that T has
  exactly one inner triangle, hence is full. So l_v = #{full T with one inner} = (V+1)/3 + n_in + sum over full T with j >= 3 inner of (j - 2).
  The tree shape at equality follows from the dual graph of N_v (V - 4 nodes, V - 5 adjacencies, connected); Perles is not needed.
- Corollary B, Even: an even edge vu needs x3(v,u) >= 1, i.e. its own thin T with special corner u; at most (V-5)/3 per corner.
  D >= (2V-7)/3 because (PC) gives N1(v) = D - (2V-7)/3 and N1 >= 0 when q = 0. Integral extremal case: V = 5 mod 12 (V = 17: d = 36, D = 9, Ne = 4).
- Corollary A1: with 3D >= (2 - 12 delta)V - 3q/2 one even gets def_v + q_v - 3N1(v) <= 12 delta V + 3q - 7.

## 3. Counterexamples and repairs for 5b, 5c, 5d, 3f
- 5b: vectors e1, e2, e3, e4, -(e1+e2+e3+e4) (positively dependent) with points 0, e1, e2, e3, e4: all lambda = +1 (pattern (5));
  with the points 0, e2, e1, e3, e4 (mirror, chi = -1): all lambda = -1 (pattern (0)), same vectors. In real maps: among 12,960 hole
  pairs (v,T) (every 4th 10-corner shape, 2 random maps each) 402 are positively dependent with all five lambda negative.
- 5c: the same data have 1,955 hole 5-sets with C_x in the open cone of the other four and FOUR positive lambda (the negative one at x).
- Exact facts (0 mismatches in those 12,960 pairs): positively dependent <=> pattern (5) or (0); C_x in the open cone of the other four
  <=> exactly one lambda positive, at x, or exactly one negative, at x.
- Repair (safe text): "For an odd 5-set Q (odd number of positive lambda, i.e. the product rule chi(Q) = product of the five phi holds):
  pattern (5) iff the five vectors are positively dependent; pattern (1) with special corner x iff C_x lies in the open cone of the other
  four. Without oddness, positive dependence means pattern (5) or (0), and the cone condition means pattern (1) at x or 'four positive,
  negative at x'." Near 1/6 almost all hole pairs are odd (P692 Thm C), so the dictionary holds for almost all pairs there.
- 5d: repair "a thin T at v with special x and lambda_v < 0 (pattern (1)) puts C_x in the cone of v + (T - x)". Counterexamples:
  at the 36 def-free corners found by search (11 corners), 39 of 72 thin T have lambda_v > 0 (an even pair; C_x not in that cone).
  In the regime of Corollary B this is not excluded by anything S25 proves; only P692's parity (near 1/6) makes it rare.
- 3f: at those corners the non-special corners u of thin T lie on edges with k_vu = 5 (130 times), 7, 8; specials on k = 6, 8, 9.
  Safe text: "the special corner u of a thin tetrahedron at v satisfies k_vu >= 6".

## 4. Tests (EXACT; own programs; failures among S25's correct claims)
| data | maps | checks | failures |
|---|---|---|---|
| all 431 shapes, 10 corners, 6 maps each (half pushed to small q; 56 with q = 0): (PC), N1, N1', w_v, def_v formula, (E1), hole w_v = direct W_v(u), sum z, side rule | 2,586 | 25,860 corners per formula; 155,160 side rule | 0 |
| same: Lemma 4(e), w_e = x0 - x3, fan symmetry A3 (ordered pairs) | 2,586 | 232,740 each | 0 |
| every 10th of 13,935 shapes, 11 corners, 4 maps each (14 with q = 0): same formulas / fan symmetry | 5,576 | 61,336 / 613,360 | 0 |
| identity (1), (E4), A0 = A4, A1 = A3 (10 and 11 corners) | 8,162 | 8,162 each | 0 |
| maps with a def-free corner (SEARCH by annealing, 11 corners, 51 shapes): all of 3a-3c per corner and fan | 25 | 25 per item, 250 per fan item | 0 |
| maps with two def-free corners (115 attempts): 3d | 4 | 4 edges (all had x3 = 0 at both ends: weak test) | 0 |
| controls: (PC) with +q_v; N1' with q_v for 2q_v | | 25,860 / 61,336 | 22,346 / 56,213 detected |
| control: x3 alone (not x1 + x3) symmetric? | | 232,740 / 613,360 pairs | asymmetric at 31,470 / 91,804 |
A def-free corner was only found at corners with >= 4 degree-3 edges and no degree-4 edge (2,540 of 13,935 shapes have one).

## 5. Safe wording
"Exact per-corner identity (S25, re-derived and tested by a second AI reader): for a simplicial 4-polytope with all edges and any
vertex map in general position, 3N1(v) - def_v - q_v = 3D - 3q/2 - 2V + 7 at every corner. If q = 0 and every hole pair has 1 or 4
positive coefficients among the hole tetrahedron's corners, then 12d = 2V^2 - 7V - 3D, D >= (2V-7)/3, d <= (V-1)(2V-7)/12, and rows (S),
the Corollary of Theorem E and, for extremal holes, (T) and (O) are all tight; this regime is consistent with every known relation,
so a bound below 1/6 must use realisability. Nobody has shown that this regime occurs at all corners of one shape."
Dictionary: use only the repaired text of section 3.

## 6. Not checked
local5.py claim (120 orders, mean cone share 1/3); section 4 searches and the stored records (S8); section 3 table rows other than those
in items 3e and 4 (only read); Prop. A3 needs no test beyond Lemma 4(e). 3d tested only with x3 = 0. No error found in the read pages.
