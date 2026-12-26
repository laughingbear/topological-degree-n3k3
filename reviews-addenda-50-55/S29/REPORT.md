# S29 REPORT (2026-12-24): cold review of S28/REPORT.md section 1 and the data claims of section 2
Reader S29 (AI, Claude). I wrote none of S28. Each step below I derived again by hand (NOTES.md steps 1 and 4). Tests are EXACT
and use only my own programs (holes29, stats29, claw29, cyc29, map29, chk29, alt29, chi29, real29, del29 .py). Nothing is running.
Words as in S25, P692 and THEOREM.md. All edges, V >= 6, maps in general position.

## 1. Verdicts
| statement (S28 sect. 1 unless said) | verdict |
|---|---|
| Definition of beta(v), both forms | CORRECT. c(n) = min_j (j + DEF(n+j)) = 0,2,1,0,2 = DEF(n). j = 0 always reaches the minimum, so the cap "j <= number of border triangles of T" never matters. The form "least def_v + q_v over sign choices" is the same as the tree form, and it depends only on K. |
| Lemma 1: def_v + q_v >= beta(v) | CORRECT (proof re-derived; side rule and border signs re-derived too). It is sharp: equality holds at every corner for odd V (cyclic). |
| Proposition 1: 12d <= 2V^2 - 7V - (5/8)B | CORRECT. The hypothesis d >= 0 is not needed: identity (1) holds for every sign of d. |
| Lemma 2 (beta = 0 iff the tree splits into 3-claws with distinct centres; a def-free corner has such a split) | CORRECT |
| Proposition 2: beta(v) >= (V+1-3l_v)/2, B >= V(V+1)/2 - 3E3 | CORRECT. The step "leaves = degree-3 edges at v" is re-proved in section 2 below. |
| Remark: gives back S8 / THEOREM.md Thm 1 (2) at M = 0 | CORRECT, exactly, including the linear term: d <= 9V^2/64 - 39V/64 + 5E3/32 |
| Remark: "strictly stronger whenever hole trees are not claw-shaped" | WRONG. Repair R1 |
| Consequence: near 1/6, B <= (96/5) eta V^2 + O(V) | CORRECT. Even B <= (96/5) eta V^2 - (56/5)V. |
| Sect. 0 and Consequence: "def-free at a positive share of corners at once requires B = o(V^2)" | WRONG as stated. Repair R2 |
| Cyclic B = V(V-5)/2 (sect. 0 without a parity condition) | CORRECT only for odd V. For even V, B = V(V-2)/2 (as the table in sect. 2 says). Now PROVED for all V >= 7, section 2. |
| Sect. 2 data: n10, n11, cyclic, V = 8, grown shapes V = 12..17, alternating cyclic map | all CONFIRMED (numbers in section 3) |
| Sect. 3 "573 claw-feasible corners" (outside my scope, noticed) | WORDING: n11 has 2,832 such corners. 573 = 2*270 + 3*11 counts only those in shapes with 2 or more (S28 NOTES says so). |

## 2. Derivations added (UNREVIEWED, full proofs)
- **Mod 3 rule.** c(n) = -n mod 3 for n = 0..4, and the n_T add up to V - 5. So beta(v) = -(V-5) mod 3 at every corner of every
  shape. Hence beta = 0 is possible only for V = 2 mod 3. At V = 11, beta is in {0, 3, 6, ...}, at V = 10 in {1, 4, ...}. This
  explains the data: n11 beta in {0,3}, n10 beta in {1,4}, and no claw-feasible corner at V = 12, 13, 15, 16.
- **Leaves = degree-3 edges (completes Prop. 2).** Take a leaf T. Its 3 border triangles share one corner u, and the link of vu
  in K contains the 3-cycle abc, so vu has degree 3. Different leaves give different u. Conversely, let vu have degree 3 with
  link abc. The link of u in N_v is a disk bounded by abc. If that disk had a corner x inside, then ux would be an edge inside
  the ball N_v. But ux is an edge of K (all edges are present), and K - star(v) meets N_v only in lk(v). So uabc is in N_v,
  with three border triangles, and abc is inner because V >= 6.
- **Equality in Prop. 2 at v** holds iff the tree has no node of degree 4 and some assignment gives every degree-3 node all 3
  of its edges, every degree-2 node 0 or 2, and every leaf none. (Equality forces this in each step of the chain. Conversely,
  such an assignment costs exactly (V+1-3l_v)/2.)
- **Near-claw structure.** Off the claws, every edge costs at least 1/2 (n = 1, 2, 4 cost 2, 1, 2). So at a corner with
  beta(v) = b, all but at most 2b tree edges lie in claws with distinct centres.
- **Cyclic, all V >= 7.** By Gale evenness the facets of C(V,4) are {a,a+1,b,b+1} (indices mod V). Then deg{i,i+1} = V-2,
  deg{i,i+2} = 3, and every other edge has degree 4. So l_v = 2 and E3 = V. A tree with 2 leaves is a path, and a path with m
  edges has beta = m/2 (m even) or (m+3)/2 (m odd). This gives beta = (V-5)/2 and B = V(V-5)/2 for odd V, and beta = (V-2)/2
  and B = V(V-2)/2 for even V.

## 3. Tests (EXACT)
| test | data | result |
|---|---|---|
| facets, holes, trees, beta by brute force (all 2^(V-5) side choices, border signs free per tetrahedron) | n10 all 431, n11 all 13,935 | all edges; every hole is a tree with V-4 nodes and V-5 inner triangles; leaves = l_v at every corner (0 exceptions) |
| B and beta, n10 | 431 shapes | B in {19,22,...,40} (counts 3,10,29,73,122,112,43,39); beta in {1,4}; E3 max 16; at most 7 corners with beta = 1 (3 shapes) |
| B and beta, n11 | 13,935 shapes | B = 24/27/30/33 in 11/270/2,259/11,395 shapes; beta in {0,3} (2,832 / 150,453 corners); E3 max 20; shape 6228: beta = 0 at 6,7,9; shape 57: at 0,1,9 |
| Lemma 2 (exact-cover claw search) and a tree DP against the brute force | 157,595 corners | 0 mismatches |
| Prop. 2 per corner and summed; mod 3 rule | all n10, n11 | 0 failures. B equals the bound in 19 n11 shapes (none claw-split), 0 n10 shapes |
| equality criterion of Prop. 2 | n10 all, n11 every 7th shape (26,211 corners) | 0 mismatches |
| cyclic (moment curve t = 1..V) | V = 7..16 | paths, E3 = V, B = V(V-5)/2 (odd V), V(V-2)/2 (even V) |
| identity (1) on integer maps (conventions asserted at every border face) | 219 maps | 0 failures; control with hole orientations reversed: 46/50 fail |
| Lemma 1 (random maps + local search lowering def_v + q_v) | 1,226 corners, n10/n11/cyclic | 0 failures. Equality: S28's map v6228_1 (d = 8, q = 4, D = 7; corners 6,7,9 def-free); alternating map (-1)^t(1,t,t^2,t^3) for odd V 7..15: def_v = beta(v) at all corners |
| S28's grown shapes (chirotope files) | g57, g57e, g6228 at V = 12..17 | all edges; E3 = 20,23,...,35 (+3 per corner); B/V^2 = 0.201..0.250; beta = 0 at 2 corners (V = 14), 1 corner (V = 17), none otherwise |
| V = 14 realisation (rows loaded with every global forbidden) | n14a | 2,002/2,002 signs = g6228_V14, facets = n14a.txt, beta = 0 at 6 and 9 |
| V = 8 sub-shapes | n10 minus 2 corners (all 19,395); n11 minus 3 (every 20th shape, 115,005) | number of beta = 0 corners is always 0 or 2: "at most 2" CORRECT |

## 4. Repairs (full text)
R1 (replaces "B is at least as strong and strictly stronger whenever hole trees are not claw-shaped"): "Proposition 1 is never
weaker than the bound from Proposition 2. It is strictly stronger exactly when Proposition 2 is strict at some corner. Equality
at v holds iff the hole tree has no node of degree 4 and some assignment gives every degree-3 node all three of its edges,
every degree-2 node none or two, and every leaf none. Equality holds at every corner of a cyclic shape with V odd (path trees),
and in 19 of the 13,935 shapes with 11 corners."
R2 (replaces "Def-free at a positive share of corners at once requires B = o(V^2) combinatorially", and the same phrase in sect. 0):
"Near 1/6 (12d = 2V^2 - 12 eta V^2) Proposition 1 forces B(K) <= (96/5) eta V^2, so the average of beta(v) is O(eta V). By
Proposition 2 this needs E3 >= V^2/6 - O(eta V^2). At a corner with beta(v) = b, all but at most 2b edges of the hole tree lie
in disjoint claws. A positive share of def-free corners only forces beta = 0 at those corners."
R3: sect. 0 "cyclic B = V(V-5)/2" -> "cyclic B = V(V-5)/2 for odd V and V(V-2)/2 for even V (proof: degree-3 edges are
{i,i+2}, so the hole trees are paths)". Prop. 1: drop "d >= 0", or say "(for every sign of d)". Lemma 1: "for every map in general position".
R4 (sect. 3): "573 claw-feasible corners" -> "the 573 claw-feasible corners in shapes with at least two (2,832 in all)".

## 5. Safe wording
"For a simplicial 4-polytope with all edges, the hole at each corner is a stacked ball whose dual tree determines a number
beta(v) with def_v + q_v >= beta(v) for every generic map. Hence 12d <= 2V^2 - 7V - (5/8) sum_v beta(v). This recovers the
edge-degree bound d <= 9V^2/64 + 5E3/32 - O(V) and is sharp for cyclic polytopes with an odd number of corners. A constant
below 1/6 would follow (for shapes with all edges) from sum_v beta(v) >= eps V^2; this is open." Status: PROVED, UNREVIEWED by a
human. Not new in substance beyond the beta form: the E3 bound is THEOREM.md Thm 1 (2).

## 6. Not checked
I only read P686 (d) and sect. 3 and re-derived the side rule (S27 also did). I did not check S28 sections 3 and 4 (sign
models, annealing, the 206 impossible pairs), apart from the map v6228_1 and the V = 14 realisation. I made no literature
search. The stacked-ball fact (Perles) I used as background; my own argument above shows no inner edges, and the data confirm
that every hole is a tree.
