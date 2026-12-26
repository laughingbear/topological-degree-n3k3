# REPORT B188 - review of P692, sections 1 to 4
## 1. Result for a non-mathematician
The average theorem (Theorems A and B) is **correct**; my own exact program found no exception and hand-made hard cases did not break it.
The rule near 1/6 (Theorem C) is **correct**, and it is true in a stronger form with a shorter proof (exceptions of size eta instead of the square root of eta).
The last paragraph, "Use", has **one real error**: the parity rule may be used only for extra corners chosen at random, not for the corners of the piece itself.
Used on the piece's own corners it is contradictory at once, and a computer would then "prove" c* < 1/6 wrongly. The repair is easy and is given below.
Nothing here proves c* = 1/8 or c* < 1/6. This is one review by one reader.

## 2. Verdicts
| Claim | Verdict |
|---|---|
| T1, T2, T3, T4 | correct (V >= 6 for T2) |
| Theorem A | correct |
| average of the sum of N_v, division, telescoping, bounds on b_s and n_s, sizes 5 and 6 | correct |
| Theorem B with 1/8 | correct; 3/32 is also true, 1/16 if no edges are missing |
| Consequences (i), (iii), (iv) | correct |
| Consequence (ii) | correct for families; for random models after repair (R1) |
| Section 1 item 1, "typical smaller shapes inside it do not beat it" | too strong, repair (R2) |
| "Where the gap is" | correct |
| Theorem C, step 1 | correct |
| step 2 | correct, but random deletion is not needed; sqrt(eta) can be replaced by eta (R3) |
| step 3 | correct |
| step 4 (parity for every z) | correct after small repair: z not a corner of T (R4) |
| "Use": steps bounded-to-one | correct |
| "Use": random corners, edges present for almost all choices | correct, reason supplied (section 4) |
| "Use": parity for all objects of the piece; criterion as worded | **wrong as worded**, correct after repair (R5) |
| Section 1 item 3 (certificate tests, "section 5") | not in my text, not reviewed |
Derived again by me: everything in sections 2 to 4. Only used as known: P686 (I <= 3M, F = E - V, the hole filling) and the Clarkson-Shor bound.

## 3. Repairs
**(R1)** For random models one must ask that the corners are almost surely in convex and general position (for example a distribution without atoms on a sphere). Otherwise s counts points, not corners, and the theorem was not shown for that.

**(R2)** Theorem B speaks of the average over random subsets AND over a long range of sizes. In a range [delta V, V] its constant 1/8 only bounds the average excess over 1/8 by 1/(8 ln(1/delta)). An excess of 1/24 (that is, 1/6) in all sizes down to about V/20 is not excluded by it. Say: "random smaller shapes cannot beat 1/8 by a fixed amount, on average, at all sizes of a long range".
Better near 1/6 (own, UNREVIEWED): there b_V and n_V are O(eta), so the sum in Theorem B is at most 1/32 + O(eta). So average density 1/6 cannot hold at all sizes from 0.47 V to V.

**(R3) Theorem C with eta instead of sqrt(eta) (own, UNREVIEWED; identity tested EXACT).** Let H(u) = sum over all pairs (v,T) of the D-term of T on P - v at u. The text computes
 H = - sum g + 1/2 #{lambda_v > 0} + 4 A_1(P).
Every term of H is >= 0 by itself, so H >= 0 directly. No deletion, no epsilon, no Clarkson-Shor.
For every pair, by the table of signs: g - 1/2[lambda_v > 0] = (a - 3)/2 + 1/2[the number of positive lambda is even].
With sum a = 4p + 2E - 4V + 2I and the number of pairs 2E - 3V + I this gives, for every shape with V >= 6, every map and every generic u,
> **2H(u) + #{pairs with an even number of positive lambda} = 8D(P) + I - V.**
Step 1 exactly: 7V + M + (3M - I) + (5/2)q + 3D + sum def = 2V^2 - 12d <= 12 eta V^2.
Pairs outside patterns (5) and (1) have an even number of positive lambda, or def >= 1. So
 (pairs breaking the rule) + (pairs with non-zero term at u) <= 8D + I - V + sum def <= **36 eta V^2**, for each u.
In K the parity rule fails for at most 2D + q <= **8 eta V^2** tetrahedra, for each u.
"V large" is automatic: P686 gives 7V <= 12 eta V^2, so all O(V) errors are O(eta V^2).

**(R4)** If z is a corner of T, C_z has three coefficients 0 and "number of negative signs" has no meaning. Exclude these. There are only O(V) such pairs for each z (tetrahedra at z with one corner beyond = triangles with one point beyond in the 3-dimensional corner figure; exactly 4V - 16 if all edges at z are present, tested).

**(R5) Line "almost every such object has all objects within r steps obeying the rule and the parity rule".**
The proof gives O(eta)V^2 exceptions for each FIXED z. So over all (object, z) there are O(eta)V^3 exceptions. But pairs (object, corner z of its own piece) number only O(V^2), so all of them can be exceptions.
They really are, in the simplest case: take z = v. Pattern (5): all five lambda positive means C_v = minus a positive combination of the four vectors of T, so 4 negative signs, even; the rule asks for odd. Pattern (1): C_v has 3 negative signs, odd; the rule asks for even. **So parity at z = v fails for EVERY pair that obeys the rule** (O(eta)V^2 + V exceptions to Theorem C are allowed there, since |N_v| <= V + i_v; no conflict).
Hence with the words of the text a single pair (v,T) is already an "impossible piece".
Second flaw: "one such piece is impossible" is not enough. A particular piece need not occur in the shape.
> **Repaired criterion.** Fix r and k. Consider all possible types of: the r-step piece around an object, plus k further corners outside it. Demand: every tetrahedron of K in the piece positive; every pair in it of type (5) or (1); every object of the piece obeys parity for each of the k FURTHER corners; all edges to and among the further corners present; real points and vectors in R^4. If NO type can satisfy this, then c* < 1/6.

It may be strengthened: instead of k single corners take k independent random objects with their own pieces; parity then holds for objects of one piece with corners z of ANOTHER piece (reason in section 4). Any certificate test already run should be checked for the use of parity inside one piece.

## 4. Details
**T1.** The corners j with all other coefficients positive count 4, 1, 0. W_v(u) is the degree of the link of v, seen modulo C_v, so it does not depend on u; the signed count over N_v gives the same number. A_4(u) = A_0(-u) = d, so A_1 = (sum w_v) - 4d for every u, and A_3(u) = A_1(-u) = A_1. 2|A_1| <= number of tetrahedra with an odd number of negative signs <= F.
**T2.** Boundary of v*T = T - v*(boundary of T). Oriented so that the pieces v*triangle agree with K, T appears with minus its orientation on P - v. Inner triangles cancel, border triangles give the star of v. A_1 at a fixed u is additive over oriented tetrahedra. For five vectors A_1(boundary of S) does not depend on u, by T1 for S.
**T3.** The five vectors have one linear relation; lambda is, up to one common sign, its sign pattern. Degree is +1/-1 exactly for all positive/all negative. Table: 5 positive 5-4 = 1; 4 positive 1; 3 or 2 positive 0; 1 positive -1; 0 positive -5+4 = -1. **T4** follows from the orientation of T in T2.
**Theorem A.** c = 1: g = 1, term 1. c = -1: g = -1, term -1. c = 0: term -g <= 1. Equality holds for both patterns (5) and (1), so Theorem A alone cannot separate 1/6 from smaller values.
**Average.** Sum_v i_v = Sum_v E(P-v) - (s-2)E(P), because every edge of P not at v stays an edge of P - v. In missing edges: (s-2)m_s - s m_(s-1). With 2E - 3s this is s(s-1) - 3s + (s-4)m_s - s m_(s-1). After division: (s-4)/((s-1)(s-2)) <= 1/(s-2), and (s-4)m_s <= (s-2)m_s. The a-terms give b_(s-1) - b_s on the left. Size 5 is the 4-simplex (F = 5, |A_1| <= 1); size 6 is the first use of Theorem A, where P - v is a simplex. Fine.
**Theorem B.** Right side sums to at most (b_V - b_r) + (n_V - n_r) <= 1/2 + 1/2; divided by 8: 1/8. Sharper: |b_s| <= 1/4 - n_s/2, so the total is at most 1/2 + 1/4 = 3/4, that is 3/32.
**(i)** Sum of 1/(s-2) from r+1 to V is at least ln((V-1)/(r-1)). (ii) to (iv) follow; d_s is always an average over subsets, not a statement about each subset.
**12d.** Sum of def = Sum a - (number of pairs) - 3 Sum c gives 3 Sum w = 4p + I - V - Sum def; with A_1 = D - q/2 and p = F - q the formula of the text follows. Counts: number of pairs = V^2 - 4V + M - (3M - I), Sum a = 3V^2 - 11V - 2(3M - I) - 4q, so 2/3 and 1/3.
**Step 2 as written** is also right: (4 corners kept, j removed), at most const (j+1)^2 V^2 tetrahedra with at most j beyond, j = 1 matches the pairs (v,T) one to one, contribution eps(1-eps)^4 H, |A_1| <= 4 eta V^2.
**Step 3.** Values 1/2, 1, -1, -1/2 are right; sum = (beta + gamma)/2.
**Bounded-to-one.** t to t' in K: 4 to 4. t to (v,T) on t - v: T is unique and not in K (the triangle t - v lies in only two tetrahedra of K); at most 4 to one. (v,T) to a neighbour in N_v: 4 to 4. (v,T) to v + border triangle, or to the K-tetrahedron on the other side of a border triangle: v is determined by the triangle and the K-tetrahedron, at most 4 to one. So the bad share grows at most by a constant factor per step.
**Edges to random corners.** For a random object, a corner in a given place is any fixed corner x with probability at most const/V: K has 2m_x - 4 tetrahedra at x, O(V) pairs have x in T, and |N_x| <= V + i_x with sum of i_x = O(eta)V^2 (leave out a share O(eta) of pairs). Since M <= 12 eta V^2, an edge from such a corner to a random corner is missing with probability O(eta). The same density bound proves parity between two independent pieces.
**Extra remark (own, UNREVIEWED; tested EXACT).** Sum_v (d(P) - d(P - v)) = #(all five positive) - #(all five negative). Near 1/6 this is 2V^2/3 = 4d, while a steady density would give 2d. So removing one random corner lowers d/V^2 at twice the rate 1/V, on average: the shapes are fragile to first order.

## 5. Tests
All signs with 128-bit whole numbers; own/check.cpp, nothing copied. Averages over all subsets of each size are exact, from the number of corners beyond each tetrahedron; own/brute.py confirms the inequality for V = 7, 8, 9 by taking every subset separately with fractions (36 cases). The Theorem B sums in check.cpp are FLOAT (long double) sums of exact numbers.
- Random: V = 6..16, 200 shapes each (2200, of which 1571 with missing edges), about 26,000 maps, directions u drawn at random: 0 violations.
- Alternating vectors on moment-curve and trigonometric corners, both mirror images, V = 9..33: 0 violations. V = 33: d = 120, Theorem A 495 <= 957.
- Hill climbs for large d, small gap in Theorem A, large Theorem B sum, V = 7..13 and 21: 0 violations.
- Largest ratio left/right in the averaged inequality: 0.8125. Largest sum in Theorem B from size 6: -0.0229; over all windows: -0.0004. So Theorem B was never near its limit in these sizes; the tests say little about how sharp it is.
- Checked besides A and the averages: T1 to T4 (w_v at each corner, differences of A_1 and d), D term by term, 12d, H, the new identity, the rule bound, failure of parity at z = v for every rule pair, 4V - 16.
- Four planted errors were all detected (run-controls.txt).
- The GUESS in the text that cyclic maps are fragile is right for V = 33 (EXACT): average d_s/(s(s-1)) = 0.114, 0.092, 0.063, 0.035, 0.022 at s = 33, 30, 24, 15, 10.
- No shape near 1/6 is known, so Theorem C itself was tested only through its identities.
Run again: cd own; g++ -O2 -o check check.cpp; ./check random 2 6 16 200; ./check special 3 9 33 6; ./check climb 10 7 13 2500 0 (also 11 .. 1, 12 .. 2); python3 brute.py.

## 6. Next step
Put R3 and R5 into the text, check the certificate programs for parity used inside one piece, and have the identity in R3 read by a second person.
