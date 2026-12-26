# S15 report (2026-12-24): cold review of S12's Theorem E / F, and its use towards 1/6
Helper S15 (Claude). Own new statements: UNREVIEWED (one AI reader). Tests: EXACT (integers) unless marked FLOAT / SEARCH.
Files: IDENTITY.md (publishable text of Part 1), PART2.md (Part 2 with full proofs), NOTES.md, programs listed in section 6.

## 0. Verdicts in one place
- **S12 Theorem E (E1)-(E5): correct as written.** Proved again line by line (section 1). Holds for **every integer 3-cycle**
  (closed oriented triangulated 3-manifolds, pseudomanifolds, sums of simplex boundaries with weights): convexity is used nowhere.
- **S12 Corollary 4d <= (V-1)D + (V-7)q/2: correct**, also for every 3-cycle (q = total negative weight). Sharp (cyclic maps).
- **S12 product-rule translation (prod sign alpha = s_t <=> chi(t+w) = prod phi): correct** (parity 6,3,2,3,6; orientation argument).
  This is the only place where convexity enters.
- **S12 Theorem F: correct as written** (all corners then have the same even m, d = (V-1)(m-2)/8; all edges: V odd, (V-1)(V-3)/8).
  Vector form F' holds for every closed combinatorial 3-manifold.
- **S12 section 5: correct** (the identity lives at the scale V; near 1/6 it needs D + q/2 >= (2/3 - 4 delta)V). One addition:
  S10 Cor. 3(iv) (#{t: t+w even} = 2D + 2 - m_w) holds for every q, not only q = 0 (bad-count at u = C_w + delta).
- Success criteria of Part 2: (1) c* <= 1/6 - delta: **not reached.** (2) new inequality at the scale V^2: **partly** - Theorem R
  (PART2 section 4) is new and at the scale V^2, but it bounds the location of the exceptional pairs, not d. (3) smallest pattern:
  **reached in the form "what Theorem E does and does not force locally"** (PART2 section 7).

## 1. Part 1: S12 sections 1-3 and 5, step by step (derived again, not only read)
| step | verdict | remark |
|---|---|---|
| (L2) W_w(u) = w_w for all general u | correct | S8 proves it with the hole; it is also the degree of the link 2-cycle (IDENTITY Lemma 1), no convexity |
| (L3) A_1 independent of u | correct | sum_w W_w = 4A_0 + A_1 is pure counting; A_0 constant for any 3-cycle |
| u = -C_w + delta is general | correct | coefficients near -alpha (nonzero) resp. -1 and the quotient coefficients of delta |
| (E1) A_1 = N1(w) + w_w | correct | |
| (E2) a_1(delta) = a_1(-delta) = a_2(delta), a_0 = a_3 = w_w, sum = p_w - q_w | correct | |
| (E3), (E4), (E5) | correct | (E5) uses sum_w (p_w - q_w) = 4(p - q) |
| Corollary | correct | -N1(w) <= #neg t without w; sum = (V-4)q; A_1 = D - q/2 |
| product rule <=> prod sign alpha = s_t | correct | transpositions |i-k|-1; o(t) = (-1)^k chi(Q) since Q and P lie on the same side of t |
| Theorem F | correct | P_w = 2m_w - 4 (link is a 2-sphere); A_1 one number => m_w constant, even |
| Remark (iii) (rule without q = 0) | correct | under the rule N1, N1' count only negative t |
| section 5 numbers | correct | D + q/2 >= (2/3 - 4delta)V from 4d <= (V-1)(D + q/2) |
Not checked: S12 section 4 (SAT enumeration; outside my assignment; its line "FILLV11" is an unfilled placeholder) and section 6
(their tests; replaced by mine).
**Extensions (UNREVIEWED, full proofs in IDENTITY.md):** Lemma 1 (crossing argument: A_0, link and edge windings, A_1 constant for
every integer 3-cycle); Theorem E' (per ordered edge (a,w), in the link of a: N_0 = w_a - w_aw, N_1 = B_a - P_aw + 2w_aw,
N_2 = B_a - w_aw, N_3 = w_a with B_a = P_a/2 - w_a); Theorem E'' (per edge and vertex: mixed count = P_e - 2w_e - P_axw/2, i.e. the
winding slack sigma_e seen from every link-polygon vertex); four-projection lemma (sum_a (N_1^a - N_2^a)(w) = 3(N1' - N1)(w), so E'
implies (E3) but not (E1)); Theorem F' (vector form for manifolds).

## 2. Part 2 results (details and proofs in PART2.md)
a. **Ridge rule (UNREVIEWED, full proof).** For a triangle f of K with both tetrahedra positive, each edge of f has a label at the opposite corner of f:
   big iff the two angular steps of the edge's link polygon at that corner sum to more than pi. The apex coefficient is always
   negative; the pattern of the ridge 5-set has 1 + b(f) negative signs (b = number of big labels). Rule holds iff b odd; N1'-pair
   ("w and x on one side, a, b, c on the other") iff b = 0; N1-pair iff b = 2; positively spanning iff b = 3.
   In terms of holes: the label of bc at a is visible in the hole of b iff a is an ear of the fan D_b(c) (the hole contains acxw);
   then it is big iff that ear has no negative side, which near 1/6 holds for all but O(eta V^2) fans.
b. **Small labels (UNREVIEWED, full proof):** S_e <= 2 sigma_e unless all labels are small (then k_e > 4w_e); sigma_e = 0 => all big (degree 3, all
   maximal-winding edges). Ears of x_1 = 0 fans are big, so near 1/6 all-small edges are rare; in an x_1 = 0 fan every small vertex is a
   corner of a fan triangle with 3 negative sides; sigma_e <= (k_e - 3)/3; G(a,w) = x_2(a,w) - x_1(a,w) (Theorem E' meets the fan).
c. **Search R5 (EXACT exhaustive, k <= 12, up to 2*10^7 types):** with the two fans of P686 Prop. 7 (x_1 = 0, no common diagonal),
   S_e <= sigma_e always; with one fan S_e <= sigma_e + 1. Proof for all k: open.
   Adding the full Prop. 7 condition (union of the fans = stacked 2-sphere): feasible only k odd/sigma 0, k = 8,10,12/sigma 1,
   k = 11/sigma 2 (k <= 12); none at k = 4, 6 (reproduces P686 (Fa) and S11 Lemma 8 - a check of the model); S_e <= 1 throughout.
d. **Theorem R (UNREVIEWED, full proof for q = 0, M = 0; EXACT tests):** 6 n_0 + 44d + 11D <= 8V^2 - 29V, where n_0 = number of triangles with b = 0;
   and Far >= 8d - 2F + 2D - 2n_0, Far = part of sum_w (N1' - N1) from pairs (t,w) with no triangle of t spanning a tetrahedron of K
   with w. **Near 1/6: n_0 <= V^2/9, so ridges carry at most 2V^2/9 of the needed V^2/3; at least V^2/9 must come from far pairs.**
   Also 2n_3 >= 44d + 11D - 6V^2 + 23V: near 1/6 at least 2V^2/3 ridge 5-sets are positively spanning (all big labels).
   Answer to question (a): the sum over ridges is NOT enough; exceptional pairs far apart are forced (q = 0, M = 0).
   Equivalent form: d <= (9/56)V^2 + (3/56)(Far + (2/3)#all-small - (14/3)D) + O(V). The far part is not bounded by anything known
   (bounding it by far rule failures only returns the Corollary), so this does not lower 1/6.
e. **Localisation (question b):** E' gives one identity per ordered edge, E'' one per (edge, vertex), at scale V^2 and V^3, but summed
   they return (E3): bookkeeping of edge windings, no inequality. Pencils: for a general 2-plane, along a half great circle every
   triangle hyperplane is crossed once and each crossing moves exactly one of the 2D "bad" tetrahedra across it (UNREVIEWED, full proof, EXACT test
   150 maps): the bad tetrahedra perform trails covering each of the 2F adjacencies once. For u near the plane of an edge ab, the star
   of ab holds 1 + sigma_ab bad tetrahedra in two quadrants and k - 1 - sigma_ab in the other two. Averaging over planes:
   d = sum_t s_t mu_0(t), 2D = sum_t mu_bad(t) (solid-angle fractions of the orthants of C_t): near 1/6 the odd orthants of almost
   all tetrahedra are tiny (mean O(eta)), i.e. almost all quadruples C_t are nearly degenerate. No V^2 inequality came out.
f. **Regimes (question c):** the stability version of Theorem F is the Corollary itself; regime (i) (D <= KV, q <= kappa V) is closed
   iff K + kappa/2 < 2/3 (then d <= (K + kappa/2)V^2/4 + O(V)). Sub-shapes cannot help: q(P - v) >= q - q_v + w_v - #(-,4)_v, about 2V/3
   per removed corner near 1/6 (P692 T4), so the term (V-7)q/2 destroys the Corollary after one removal; S10 Cor. 1 lowers D by only
   1/2 per corner. This is why the route stops, in both regimes.
g. **Smallest pattern:** Theorem E forces per corner about V/3 failures among V^2/2 pairs, which can sit far (density 2/(3V)), so it adds
   nothing to bounded certificate pieces. Parity at ridges is NOT implied by P692 (per-corner exceptions O(eta V^2) exceed the 2V ridges).
   In the smallest regime allowed by E (D = (2/3 + o(1))V, q = M = 0): n_2 <= (V-1)D - 4d = o(V^2), so almost every triangle has
   b in {1, 3}, b = 0 on at most V^2/9, and (from 2(n_0 + n_1) <= 3n_0 + 2n_1 + n_2 <= 2 sum sigma ~ V^2/3) b = 3 (positively spanning ridge
   5-sets) on at least about 5V^2/6 of the V^2 triangles.
   Local constraints a search can add: PART2 section 7 (a)-(f). An edge-level pattern meeting all known constraints: one third of
   the edges each of degree 3 (sigma 0), 7 (sigma 0) and 8 (sigma 1, w = 3); then every label is big, every ridge 5-set is positively
   spanning and the whole excess sits at far pairs. So an obstruction to 1/6 must see far pairs or several edges together.

## 3. Tests (own programs; no code of S12 or other helpers used)
| statement | data | count | failures |
|---|---|---|---|
| E1-E5, T1, Corollary, D >= 0, Prop. 2, Thm F | n10 all 431 shapes / n11 1,394 shapes / paraboloid 300 shapes (297 with missing edges) / stored rec+cyc | 1,722 / 4,177 / 899 / 98 maps (36 Thm-F cases) | 0 |
| E1-E5 on integer 3-cycles | weighted sums of simplex boundaries, V = 6..10 | 2,993 maps | 0 |
| control: non-cycles | one tetrahedron deleted | 60 | 60 detected |
| E' all four formulas | convex maps / 3-cycles / non-cycle control | 64,000 pairs / 579 / 579 | 0 / 0 / 579 detected |
| E'' | all-positive edges, every polygon vertex | 22,000 | 0 |
| ridge rule, apex sign, N1'/N1 <=> b = 0/2 | triangles of random, n10, stored maps | 16,900 | 0 |
| label = angle condition (FLOAT) | random sample | 4,600 | 0 |
| S_e <= 2 sigma_e (+ all-small rule) | all-positive edges | 5,300 (29 all-small) | 0 |
| ears, border signs, G = x_2 - x_1 | fans | 8,500 / 100,000 / 5,400 | 0 |
| half-circle lemma | random shapes 7..11 corners | 150 maps | 0 |
| Theorem R (R1)-(R7), (E5), sum def identity | 142 random q=0 maps (10 corners) + 12 stored q=0 maps up to 21 corners | 154 | 0 |
| Search R5 (exhaustive types) | k = 5..12 | up to 2.0e7 types per k | S <= sigma always (two fans) |
Programs: lib15.py, shapes15.py, testE.py, testEp_cycles.py, test2.py, halfcircle.py, ridge_stats.py, checkR.py, checkR2.py,
qzero.py (SEARCH for q = 0 maps), measure.py (FLOAT), fan/fanexact.cpp, fan/fan2.cpp, fan/fandump*.cpp, fansearch*.py (float, superseded).

## 4. Errors found
- In S12: none in sections 1-3, 5. Placeholder "FILLV11" in section 4 (not reviewed).
- In my own work (corrected before writing): (i) a first count used sum_y k_ay = 2p_a instead of 2(3m - 6); (ii) a first draft of
  PART2 claimed that ridge parity follows from P692 - false, P692's parity is per corner only up to O(eta V^2) exceptions; (iii) (R5) first
  stated with -2n_2, corrected to -n_2 (a 2-big triangle at a degree-3 edge may share its N1-pair with another triangle); (iv) a first
  hope that all-small edges have ratio 5/2 near 1/6 is excluded by the ear lemma.

## 5. What was not checked / open
- S12 section 4 and its SAT data; Hints 5, 6 of HINTS-2.
- Search R5 for k > 12 (proof open); k = 13 run stopped after 3 of 12 chunks (S <= 1 there), not done. Theorem R with q > 0 or M > 0: negative tetrahedra on high-degree edges and missing diagonals
  spoil the clean bounds; only q = 0, M = 0 is claimed.
- No near-1/6 maps exist to test the near-1/6 statements; they are consequences of exact identities plus the error terms of P692.

## 6. Memory / facts for the coordinator (from this session's work only)
- Theorem E needs no convexity; the convexity sits only in the product-rule translation.
- Near 1/6 (q = M = 0) at least one third of the excess N1' - N1 sits at far pairs; ridges at most two thirds (probably at most one
  third, Search R5).

## 7. Wording safe tonight
"Theorem E (S12, checked by a second AI reader, exact tests): for every vertex map of any 3-cycle, w_w = A_1 - N1(w) at every vertex;
hence 4d <= (V-1)D + (V-7)q/2. If all tetrahedra are positive and the product rule holds at every 5-set facet + corner of a convex
4-polytope, then d = (V-1)(m-2)/8 exactly. Near 1/6 this requires about V/3 rule failures per corner; at least a third of them
(q = 0, all edges) must sit at pairs that share no triangle (AI, one reader). None of this lowers the constant 1/6."
