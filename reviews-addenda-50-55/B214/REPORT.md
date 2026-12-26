# REPORT of reader B214: cold review of B203's IDEAS.md (mathematics and logic of the finite check), 2026-12-25

I wrote none of IDEAS.md or REPORT.md of B203. I re-derived every step below by hand and checked the exact statements with my own
programs (section 3). The programs of B203 were read only for their logic (what is imposed and why); their code is B215's item.
Words: shape, corners, edges, tetrahedra (facets), star of an edge f = pq (p, q and the link corners c_1..c_k), extra corner g.
"All edges" = every two corners joined (M = 0). Near 1/6: 12d = 2V^2 - 12 eta V^2, d > 0 after a reflection, eta -> 0.

## 1. Verdicts

| item | verdict | reason in one line |
|---|---|---|
| 1a. Rules (i), (ii), (iii) | **CORRECT** | (i), (ii) are Theorem C of P692; (iii) is Theorem D, consequence (ii), read at a fixed level L (count in 2.1) |
| 1b. Rule (iv), parity at level L (new) | **CORRECT** (re-derived in full) | 2D(S) >= number of wrong facets of S for u = C_g; D_s increases with s when all edges are present; share 2^(-4-L); add "g not in T" |
| 1c. Parity for a corner of the star? | **CORRECT: never used** | both programs put parity clauses only on the extra corner g; P692's warning is respected |
| 2. "A fact belongs to O(1) stars"; choice of g | **CORRECT** (even with O(eta)V^2 in place of O(sqrt(eta))V^2) | at most 8 + 6 = 14 stars per fact (planar link: no K_3,3); averaging over all V corners g (count in 2.2) |
| 3. Marks, blocks, Identity 2, the 72r edges | **CORRECT** | every line re-derived; 72r is a valid bound (36r also works) |
| 4. Identity for psi | **CORRECT** | sums of a, b, c, z are 4m_2, 4m_1, m_1, 6m_0 and E - E3 = V + m_0 + 2m_1/3 + m_2/3; exact on 443 real shapes |
| 5. End of claim 2; claim 1 directly | **CORRECT WITH REPAIR** | word formulas, the 44 words, the nine words (exactly nine), psi <= -1/24, degrees >= 13, 1/7200 all right; but **"degrees 4 and 6 are impossible altogether" has no support**: 10 words of degree 4 and 6 with psi >= 0 were never checked. Repair by known theorems: E4 + E6 <= 38.4 eta V^2 |
| 6. The finite check (logic) | **CORRECT** (logic), **with the same repair** for degrees 4 and 6 | every imposed condition is true for every typical real star with a good g; "forced" sides and the fan rule are sound; the 44 words (claim 2) and the 9 words (claim 1) are exactly the cases the count needs, apart from degrees 4 and 6 |
| 7. Conclusion | see 2.7 | if the computer part is right: for shapes with ALL edges and \|d\|/V^2 -> 1/6, E3 <= (1/4 - 1/7200 + o(1))V^2 and 4n_5 + 2n_7 + n_8 >= (1/1200 - o(1))V^2. Closes gap 2 for shapes with all edges only; then gap 1 alone suffices for them. Nothing for missing edges |

My own additions below (the explicit constants, the repair for degrees 4 and 6, 36r, the quantitative form of claim 1) are UNREVIEWED.

## 2. Arguments

### 2.0 What near 1/6 gives with all edges (inputs)
With M = 0 also I = 0 (I <= 3M). The identity in the proof of Theorem C (P692, from P686) reads 7V + (5/2)q + 3D + Sum def = 12 eta V^2.
So q <= 4.8 eta V^2, D(P) <= 4 eta V^2, and by (4.1) even <= 8D - V. All terms are >= 0.

### 2.1 Item 1: the rules
**(i)** all but q <= 4.8 eta V^2 surface tetrahedra are positive. Same as P692. CORRECT.
**(ii)** all but 36 eta V^2 hole pairs (v,T) have pattern (5) or (1). This is Theorem C. CORRECT.
**(iii) Product rule at level L.** The product rule is a property of the five corners and their five vectors alone
(chi(S) = product of the five phi(S - i)), not of the shape around them. Theorem D with I_s = 0 (every smaller shape of a shape
with all edges has all edges) gives D_s - D_(s-1) = (even_s + s)/(2s) for 6 <= s <= V. Summed: Sum_s even_s/s = 2D(P) - 2D_5 - (V - 5)
<= 8 eta V^2. Take s* in [V/4, V/2] with the smallest even_s: even_(s*) <= 8 eta V^2 / (ln 2 - o(1)) < 12 eta V^2. A pair (v,T) with
exactly L corners beyond T, v one of them, is a hole pair of a random s*-subset whenever the subset holds the five corners and none of
the other L - 1; this has probability rho^5 (1 - rho)^(L-1) (1 + o(1)) >= 4^(-5) 2^(-(L-1)) (1 - o(1)), rho = s*/V. Hence at most
6144 * 2^L * eta V^2 (1 + o(1)) such pairs break the product rule. CORRECT (P692 states it "at every size"; the level form is a correct reading).
**Theorem D itself** is listed in the ledger (R62) as UNREVIEWED in its second part. I derived it again: the facets of P - v are the
facets of P without v (same orientation) and the hole N_v, so Sum_v D(P - v) = (V - 4)D(P) + H; with (4.1), 2H = 8D + I - V - even,
this is V D(P) - Sum_v D(P - v) = (V + even - I)/2. I also derived (4.1) again: H = 4A_1 - Sum g + (1/2)#{lambda_v > 0} from (T2), (T4);
the table g - [lambda_v > 0]/2 = (a - 3)/2 + [number of positive lambda even]/2 holds in all ten cases; Sum a = 4 #pairs - Sum z
= 6p + 2q - 2V + 2I (negative inner triangles 2E - 4V + 2I, negative border triangles 4q: degree-bounds page section 4);
#pairs = 2E - 3V + I. Exact test of Theorem D: 1302 maps, no failure (section 3).

**(iv) Parity at level L: full derivation.**
1. For any smaller shape S (convex hull of a subset) and any general direction u,
   D(S) = A_1(S) + q(S)/2 = (1/2)#{positive facets of S with an odd number of negative coefficients of u}
   + (1/2)#{negative facets of S with an even number}. Every term is >= 0, and D(S) does not depend on u (T1 of P692).
2. Take u = C_g, moved a little. For a facet t of S with g not in t, the signs of the coefficients of u in the basis t are those of C_g
   (all non-zero, as any four vectors are independent). Call t *wrong for g* if its sign differs from (-1)^(number of negative coefficients).
   Then 2D(S) >= number of wrong facets of S not containing g. This holds whether g is a corner of S or not.
3. D_s = average of D(S) over all subsets of s corners. By Theorem D, D_s - D_(s-1) = (even_s + s - I_s)/(2s) >= 1/2 when all edges
   are present (I_s = 0). So D_s grows with s, and D_(V/2) <= D_V = D(P) <= 4 eta V^2.
4. Let T be a 4-set, g not in T, with exactly L corners of P on one side of its hyperplane ("beyond"). In every smaller shape that holds
   T and none of these L corners, T is a facet whose inner side is the other side. **"Positive, seen as a tetrahedron of the smaller
   shape"** means: det(C_T) is positive when T is written in its outer orientation as a facet of conv(P minus the L corners), the outer
   side being the side of the L corners. It is the same for every such smaller shape. A random subset of V/2 corners is such a shape with
   probability C(V-4-L, V/2-4)/C(V, V/2) = 2^(-4-L)(1 + o(1)).
5. So (number of wrong T at level L) * 2^(-4-L)(1 + o(1)) = average number of wrong level-L facets of S <= 2 D_(V/2) <= 2D(P), i.e.
   **at most 2^(L+5) D(P)(1 + o(1)) <= 2^(L+7) eta V^2** for each fixed g. For "at most L corners beyond", add the levels: 2^(L+6) D(P).
6. In (iv) g may be any corner not in T, on either side of T (also beyond it). In the check g is never beyond a used fact (clause "h
   implies g not on that side"), so only the inner-side case is used. At L = 1 this agrees with P692 (type (1) is positive on P - v).
   For a given star, g may NOT be an arbitrary corner: it must be one of the good corners for that star (2.2: for all but O(eta)V^2
   edges at least (V - 14)/2 of the corners outside the star are good). The check assumes nothing else about g, so this is enough.
**Corrected wording (to paste):** "(iv) For each fixed corner g and each fixed L: all but 2^(L+5)D(P)(1 + o(1)) of the 4-sets T with
g not in T and exactly L corners beyond T obey: T is positive, as a facet of the convex hull of the corners not beyond T, exactly when
C_g has an even number of negative coefficients in the basis of the vectors of T."
**Parity for corners of the star:** in cegar9.py the parity clauses are made only `for g in range(n,N)` (the extra corner), in second.py
only for g = NEWC. The product rule and the patterns (5)/(1) are used for star corners beyond T; these are rules (ii), (iii), not parity.
So nothing uses parity for a corner of the star. P692's warning is respected.

### 2.2 Item 2: facts in O(1) stars, and the choice of g (the count)
- A fact of the star of f = pq is a 4-set of the star that holds p or q: {e, c, c', c''} (e an end) or {p, q, c, c'}.
- **Stars per fact.** For {e, c, c', c''}: 4 choices of the end e in T; the other end must be a common neighbour of the other three
  corners in the link of e (a triangulated 2-sphere, a planar graph, so no K_3,3: at most 2 common neighbours): at most 8. For
  {p, q, c, c'}: the edge is one of the 6 pairs: at most 6. **At most 14.** (Exact maximum on 443 real shapes: 11.)
- **Rules without g** (levels L <= k - 2 <= 10): negative facets <= 4.8 eta V^2; bad hole pairs <= 36 eta V^2 (this includes the
  "five-set full" of a mark, which is (i) plus (ii)); product rule pairs <= 6144 * 2^L eta V^2 per level. Each bad object sits on a fact
  (its 4-set). So at most 14 (4.8 + 36 + Sum_(L<=10) 6144 * 2^L) eta V^2 < 2*10^8 eta V^2 edges f have a bad fact.
- **Parity.** Sum over g of the wrong 4-sets of level <= 10 is at most V * 2^18 eta V^2 (1 + o(1)). The pairs (f, g), g outside the
  star, for which some fact of the star of f is wrong for g number at most 14 * 2^18 eta V^3. So fewer than
  28 * 2^18 eta V^3 / (V - 14) < 10^7 eta V^2 edges f have more than (V - 14)/2 bad corners g; every other edge has at least (V - 14)/2
  good ones. **Count: all but C eta V^2 edges (C < 2*10^8, absolute) have a corner g outside the star such that every fact of the star
  obeys (i) to (iv), with (iv) for g.** O(sqrt(eta))V^2 is weaker and also right. Any good g may be used; the check uses one.

### 2.3 Item 3: section 3
- **Never both, no PP or QQ.** pc_i and qc_i of degree 3 would be two degree-3 edges in the surface triangle pqc_i; then the link of c_i
  is the boundary of a tetrahedron and c_i has only 4 neighbours (S5 Lemma (i)), impossible with all edges and V >= 6. The same for
  pc_i, pc_(i+1) (triangle pc_ic_(i+1)). CORRECT.
- **Link of pc_i** = {q, c_(i-1), c_(i+1)}: the facets pqc_(i-1)c_i and pqc_ic_(i+1) put these three in its 3-cycle; c_(i-1) and c_(i+1) differ as
  k >= 4. CORRECT.
- **Identity 2**, N_1 + 2N_0 + 2m_0 + 2M = 4r + N_3: derived again (3E3 = F - m_0 + m_2, Sum j N_j = 2m_2, F = V(V-3)/2 - M). With M = 0 and
  N_3 = 0 (R1, V >= 7): N_1 + 2N_0 + 2m_0 = 4r. Exact on 443 real shapes.
- **72r.** An edge f fails if a tetrahedron at f holds no degree-3 edge (at most 6 m_0 such f) or holds a degree-3 edge e with a number of
  degree-3 link sides other than 2 (N_0 + N_1 such e, at most 18 edges f each). Under N_1 + 2N_0 + 2m_0 = 4r the maximum of
  6m_0 + 18(N_0 + N_1) is 72r. CORRECT. (Sharper, UNREVIEWED: the three tetrahedra at e have only 10 edges, 9 besides e; this gives 36r,
  then 1/3600 in place of 1/7200 and V^2/600 in place of V^2/1200.)
- **Blocks.** For a typical f, pc_i has exactly two degree-3 sides among qc_(i-1), qc_(i+1), c_(i-1)c_(i+1), so one of c_(i-1), c_(i+1) is Q. With no
  PP and no QQ, the maximal runs without O alternate P, Q and have length >= 2; a word without O is possible only for even k. CORRECT.
- **Two O side by side:** the tetrahedron pqc_ic_(i+1) holds a degree-3 edge (typical f), and none of pc_i, qc_i, pc_(i+1), qc_(i+1) has degree 3, so it
  is c_ic_(i+1). CORRECT. (Exact: the block rule holds on every typical edge of the 443 real shapes.)

### 2.4 Item 4: the identity for psi
Each tetrahedron holds 0, 1 or 2 degree-3 edges, two only as opposite edges, never f itself. A tetrahedron with two: its 4 other edges
all touch both, so it counts in a for each of them: Sum a = 4m_2. With one, e: the 4 edges touching e count it in b, the opposite one
in c: Sum b = 4m_1, Sum c = m_1. With none: Sum z = 6m_0. Edges of degree > 3: E - E3 = F + V - (m_1 + 2m_2)/3 = V + m_0 + 2m_1/3 + m_2/3.
Sum psi = (E - E3) - m_0 - m_2/3 - lambda m_1 - (2/3 - lambda) m_1 = V for every lambda. CORRECT (exact on 443 real shapes, five values of
lambda). "In a word": with the block rule and z = 0, a = sides PQ or QP, c = sides OO, b = the rest (a mark beside an O gives one degree-3 edge,
and c_ic_(i+1) cannot also have degree 3 because it touches it). CORRECT.

### 2.5 Item 5: the end of claim 2 and claim 1
**Word formulas** (typical f, z = 0). A word with m marks in B >= 1 blocks, m < k: a = m - B, b = 2B, c = k - m - B. So h = a + b/4 = m - B/2
and, for lambda = 1/4, **48 psi = 48 - 12k + 8m + 6B**; all O: 48 - 12k; all marks: 48 - 4k. 48 psi is always even, so psi < 0 gives
psi <= -1/24. CORRECT. Degree >= 13: each tetrahedron takes at least min(1/6, 1/12, 1/4, 5/48) = 1/12, so psi <= 1 - 13/12 = -1/12
for every edge, typical or not. CORRECT.
**Words with psi >= 0** (4m + 3B >= 6k - 24), counted up to rotation, reversal and P <-> Q: k = 4: 4 (all words), 5: 3, 6: 6, 7: 6, 8: 9,
9: 10, 10: 11, 11: 4, 12: 1, >= 13: 0. For k = 5, 7 to 12 these are exactly the 44 words of `need_all.txt` (by hand and by my own program).
**The nine words.** For k = 9, h >= 5 means 2m - B >= 10. B = 1: m = 6, 7, 8 (OOOPQPQPQ, OOPQPQPQP, OPQPQPQPQ). B = 2: m = 6 with O-runs 1, 2
(blocks 3+3: OOPQPOPQP, OOPQPOQPQ; blocks 2+4: OOPQOPQPQ, OOPQOQPQP), m = 7 with O-runs 1, 1 (2+5: OPQOPQPQP; 3+4: OPQPOPQPQ). B >= 3 would
need m >= 7 and m <= 6. **Exactly nine**, as listed. All other words have h <= 9/2 (h is a multiple of 1/2). There are 23 classes of degree 9 in all.
**Averages in the rigid pattern.** With E3 = V(V-3)/4 - r: m_2 = V(V-3)/4 - 3r + m_0 and m_1 = V(V-3)/4 + 3r - 2m_0, so Sum h = 4m_2 + m_1 =
(5/4)V(V-3) - 9r + 2m_0 over E - E3 = V(V+1)/4 + r edges; the edges of degree 4 to 8 number at most low, those of degree >= 10 have total
degree at most 10X, low = X + 9V + 6r (Identity 1, M = 0). So a, b, c average 4, 4, 1 and h averages 5 on the degree-9 edges, up to
O(low + r + eta V^2). If the nine words are impossible, Sum h <= (9/2) n_9 + O(low + eta V^2 + V), which gives
low >= V^2/1030 - O(eta)V^2 - O(V) (my constant, UNREVIEWED). Claim 1 CORRECT.
**The gap: degrees 4 and 6.** IDEAS says "Degrees 4 and 6 are impossible altogether", but no file of `work/` checks them: `need_all.txt`
and `words_all.txt` have no word of degree 4 or 6, `low.sh` runs only 5, 7, 8. Ten words with psi >= 0 (OOOO, OOPQ, OPQP, PQPQ; OOOPQP,
OOPQPQ, OPQOPQ, OPQOQP, OPQPQP, PQPQPQ) are left. As written, these edges are missing from n_bad.
**Repair (known theorems).** With M = 0, bound (12) of the addendum "degree 6" (TWO READERS) gives 192d <= 32V^2 - 112V - 10E4 - 5E6, so
10E4 + 5E6 <= 192 eta V^2 and **E4 + E6 <= 38.4 eta V^2** (also Cor. 3 and Cor. 4 there). **To paste:** "Edges of degree 4 and 6 are not
checked; with all edges present they number at most 38.4 eta V^2 (addendum, bound (12)), and they are counted in n_bad."
**Final inequality.** Covered edges have psi <= -1/24, the others psi <= 1. So V = Sum psi <= n_bad - (E - E3 - n_bad)/24, hence
n_bad >= (24V + E - E3)/25 >= V(V+1)/100 (E - E3 >= V(V+1)/4 by R71). With n_bad <= 72r + E4 + E6 + C eta V^2:
r >= V^2/7200 - C' eta V^2, so E3 <= (1/4 - 1/7200)V^2 + C' eta V^2, and by Identity 1 (M = 0) low = X + 9V + 6r >= V^2/1200 - 6C' eta V^2.
Since 5n_4 + 3n_6 <= 5 * 38.4 eta V^2, also **4n_5 + 2n_7 + n_8 >= V^2/1200 - O(eta)V^2**. CORRECT after the repair.

### 2.6 Item 6: the finite check (logic)
| condition imposed | why true for a typical real star with a good g | exceptions |
|---|---|---|
| 3-term relations (5 points, 4 vectors) | real determinants | none |
| every 6 points split 3\|3 (with g, and with r in the second model) | equivalent to all edges | none |
| the k facets pq c_i c_(i+1): all other corners on one side | they are facets | none |
| shadow picture of each mark, for every corner (also g, r) | P695 (B190: CORRECT); the direction used, degree 3 => shadow, needs all edges | none |
| the k facets at pq positive | (i) on facts | counted in 2.2 |
| five-set of a mark "full" (all five lambda positive) | the shadow picture makes its other two 4-sets of level 1 (p, resp. c_i, alone beyond); three faces are positive facets, so (ii) leaves only pattern (5) | counted |
| under h(T,s): none beyond: T positive; one beyond: pattern (5)/(1); each named corner beyond: product rule; parity for g | (i), (ii), (iii), (iv) at the level = number of named corners on that side | counted |
| h(T,s) from a learned fact "core => h" | the core is a minimised set of assumptions under which the second model (star + r: 3-term relations, 3\|3, facets at pq, shadow pictures) has no r on side s; every real corner outside the star satisfies all constraints of that model, so no corner of P outside the star is on that side | none |
| h(T,s) for a fan (T = other end + 3 link corners, the end e alone beyond among the star) | **fan rule, re-derived:** with no new edges the fan of (e, other end) in the hole of e has k - 2 tetrahedra; the link of the other end in conv(P - e) is a 2-sphere, so by Euler the fan disc has no inner corner and all its tetrahedra are other end + 3 link corners with e alone beyond in P. The same count in conv(star) gives k - 2 for the star version. Real fan inside star fan, same size: equal | none |
| "h implies g not on side s" | g is a corner outside the star | none |
| chi(p,q,c_0,c_1,c_2) = + | reflecting points and vectors together keeps every condition | none |

- Conventions: "positive" = phi(T) = chi(inner corner, T), lambda_i = chi(i, S - i) phi(S - i), the same in both places. If this is the mirror
  of the true convention, all conditions become exactly those of the mirror world d < 0 (patterns, product rule and parity change
  together), so the check is valid either way.
- Not imposed, so the model is only weaker (sound): the marks O, the degree-3 chords forced by OO or by a block end.
- Rotation, reversal and the swap p <-> q are relabellings, so one word per class suffices.
- **Coverage.** The count needs: for every typical edge of degree k <= 12 whose word has psi >= 0, no star exists. The 44 classes of degrees
  5, 7 to 12 are run (two programs); degrees 4 and 6 are not (repair in 2.5). Claim 1 needs exactly the nine words; they are run. Degree >= 13
  needs nothing.
- Verdict: the logic is CORRECT. Whether the code does what is described is B215's item (I read the clause builders of cegar9.py and
  second.py and found them to match the description; I reproduced second.py on two words).

### 2.7 Item 7: what is proved if the computer part is right
**To paste:** "**Theorem (UNREVIEWED counting by B203, read by B214; computer part SEARCH, two programs).** There are absolute constants
C and V_0 such that for every simplicial 4-polytope with V >= V_0 corners in general position and ALL edges present, and every vertex map
with 12|d| = 2V^2 - 12 eta V^2:
 V(V-3)/4 - E3 >= V^2/7200 - C eta V^2, and 4n_5 + 2n_7 + n_8 >= V^2/1200 - C eta V^2.
Assumptions used: all edges present (M = 0) throughout; P692 Theorem C and (4.1); Theorem D (derived again by B214); the shadow picture and
3E3 = F - m_0 + m_2 (P695, B190); R1 and R71 (R2, B191); E4 and E6 small (degree-bounds page, addendum); the sign-model impossibility of the
44 star words of degrees 5, 7 to 12. The second inequality with the nine words of degree 9 alone gives the same kind of statement with a
smaller constant (claim 1)."
- **Which near 1/6:** eta -> 0 along a sequence of shapes with V -> infinity, at any rate (error C eta V^2 with a huge absolute C: about 3*10^6 for r and 2*10^7 for low in my crude count;
  so only the limit statement is meaningful).
- **Gap 2 (ROUND-LOG):** closed for shapes with all edges present: the ceiling for degree 3 comes down by V^2/7200, and the rigid pattern
  is impossible near 1/6. **Gap 1:** not touched, but for shapes with all edges it now carries the whole question: near 1/6 at least about
  V^2/4800 edges have degree 5, 7 or 8, so proving gap 1 for these shapes is the same as proving that no shapes with all edges come near
  1/6 (gap 2 is no longer needed for them). **Gap 3 / shapes near 1/6 in general:** nothing. Near 1/6 only M <= 12 eta V^2 is known, and M = 0 is used in: the 3|3 rule
  for the star with g and r, the shadow picture, R1 in Identity 2, R71 (for E - E3 >= V^2/4), and I_s = 0 in Theorem D (rules (iii), (iv)).
  So for general near-1/6 shapes gap 2 stays open. Nothing below 1/6 is proved.
- IDEAS 7, "M = o(V)": not part of my items; it looks plausible (stars that contain a corner with a missing pair are O(MV); then R1 holds
  for all other degree-3 edges, so N_3 = O(MV)), but I did not check it.

## 3. What I checked by computer (my own programs, folder /home/claude/solve/rv/B214/)
| what | command | result |
|---|---|---|
| word classes, psi, h, the 44 and the nine words | `python3 -I words.py` (words_out.txt) | psi >= 0 classes equal `need_all.txt` for k = 5, 7..12 (44); k = 4: 4 and k = 6: 6 words with psi >= 0, not in the list; no psi in (-1/24, 0); k = 9: 23 classes, h >= 5 exactly the nine words, largest h below 5 is 9/2 |
| identities on real shapes (exact integers) | `python3 -I realcheck.py rec` and `python3 -I realcheck.py n10 0 431` (real_rec_out.txt, real_n10_out.txt) | 12 record shapes (V = 12..23) and all 431 shapes with 10 corners: psi sum = V for 5 values of lambda, Identity 2, N_3 = 0, fan rule on every edge and both ends, block rule on every typical edge (120 + 24), at most 11 stars per fact: 0 failures |
| Theorem D and independence of u | `python3 -I thmD.py 0 431 3` (thmD_out.txt) | 1302 random integer maps on the 431 shapes and 3 records: D(P) - average D(P - v) = (even + V)/(2V) exactly, D equal for two directions: 0 failures |
| reproduction of B203's second program | `rerun/`: `python3 -I second.py OOPQOPQPQ 12`, same for OOOPQPQPQ | 0 facts not confirmed, NO SOLUTION (a reproduction, not an independent check) |

**Not checked:** the code of cegar9.py and second.py line by line (B215); the other 51 SAT cases and the DRAT proofs; IDEAS section 7
(M = o(V), gap 1 counts, chains, gap 3); the identity of P686 and the proof of Theorem C (used as proved); R2 (used as proved by B191).
The real shapes are far from 1/6, so my exact tests check the exact identities and the fan rule, not the near-1/6 rules.
