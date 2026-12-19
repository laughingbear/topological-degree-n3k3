# Batch 62 cold review: P560 (pentagon family), P562 (Fable round 4), P563 (quick checks)

Referee: independent. All code is my own and lives in `/home/claude/review62/work/`. Every linking number reported as exact uses `fractions.Fraction` or exact int64 orientation tests. Each one was computed three ways: the cone/fan intersection count from A[0], the reversed fan count (−lk_fan(B, A)), and crossing over-sums in 4–6 projections (identity, a cyclic coordinate swap, and random rational maps with det > 0). A float Gauss integral was a fourth check. I checked fan-vs-projection agreement on 100 random cycles (`fancheck.py`): 0 mismatches. Compute was about 70 min on 2 CPUs.

## Verdict table

| Item | Claim | Verdict |
|---|---|---|
| 1 | P560: A against B_n gives \|lk\| = 6, 6, 8, 9, 10, 11, 12, 13 for n = 6..13 | **CONFIRMED.** All 8 pairs are exact. The fan count, the reverse fan, 6 projections and Gauss all agree. Every B_n is simple, every B_n is disjoint from A, and A is simple. A is the batch-61 pentagon. For n = 6 and 8..13, every edge of B has fan intersection +1. For n = 7, one edge has 0. |
| 1 | "= n for n ≥ 8" for this pentagon | **CONFIRMED only as ≥ n for 8 ≤ n ≤ 13** (E7). The upper side (≤ n for this A) is not proved. It is numerically supported: the Karp max cycle mean is exactly 1.0 on 7 samples of 520–1200 points. n ≥ 14 is extrapolation, although the sampled closed walk at length 14 also reaches 14. The value 6 at n = 7 is a sample maximum, i.e. a lower bound. |
| 2a | Lemma 1, Cor. 1a, Cor. 1b | **CONFIRMED WITH FIXES** (E1, E2). |
| 2b | max \|lk\|(4, n) = n − 1, upper-bound proof | **CONFIRMED (proved).** Steps 1–6 check line by line; the only error is a harmless sign slip in step 1 (E1). The numerical tests found no counterexample (see below). |
| 2b | Lower-bound recipe, lk = n − 1 | **CONFIRMED WITH FIXES** (E3). I built exact examples for n = 3..10 (`lower4.py`, `lower4_examples.json`): \|lk\| = 2, 3, …, 9. All are simple, all are disjoint, and all methods agree. |
| 2c | Planar-B identity; winding range ≤ ⌊n/2⌋ | **CONFIRMED (proved).** The T-weight criterion is right, with T_i = 1/\|h_{i+1}\|. The m = 4 criterion is right: x1x3 must cross x2x4. |
| 2d | m = 5: \|lk\| ≤ (n − 1) + ⌊n/2⌋ | **CONFIRMED (proved).** The proof is not written in the reply. It follows from the chord split A = Q + T: Theorem 2 bounds Q by n − 1, and P2 for a triangle bounds T by ⌊n/2⌋. This gives (B) only for n ≤ 5, as stated. |
| 2e | Even-m sketch; mn/4 − 1 attained | Upper-side argument **REFUTED as written** (E4). Lower bound **CONFIRMED by my own construction**: exact \|lk\| = mn/4 − 1 at (4,4), (4,6), (4,8), (6,6), (6,8), (8,8), (6,10), (8,10), (10,10) and (10,12). Upper bound mn/4 − 1 is proved only at m = 4 (E5). |
| 2f | Conjecture R | **CONSISTENT** with every known exact value. R implies (B). It stays a GUESS. Predictions are listed below. |
| 3 | (5,9) pentagon: convex position, bipyramid, apexes v3, v4, only interior diagonal (v3, v4) is an edge of A | **CONFIRMED WITH FIX** (E6: the labels are 0-indexed). |
| 3 | SAT regression | **CONFIRMED.** (4,7): K6 SAT (0.5 s; the model's χ re-evaluates to 6), K7 UNSAT (cadical153 35.9 s; maplechrono 44.5 s). (4,8): K7 SAT (1.0 s; re-evaluates to 7), K8 UNSAT (cadical195 257 s; maplechrono 186 s; cadical153 did not finish in 1100 s). The encoder `validate` mode on (4,5) with 25 random real configurations gave 0 mismatches. |
| 4 | Over-claims | See the list below. |

## Item 2b in detail (key item)

Checked line by line:
- **Labels.** D2 = [v2v3v4] + [v2v4v1] is the faces β1 = 0 and β3 = 0. D1 = [v1v2v3] + [v1v3v4] is the faces β4 = 0 and β2 = 0. Both are correct. ∂D1 = ∂D2 = A, and D1 − D2 = ±∂Tet. D1 is exactly the fan of A from v1.
- **Steps 1–2.** lk = n forces I(e, D1) = I(e, D2) = 1 on every edge. Then every vertex of B is outside Tet, and every edge enters through D2 (face 1 or 3) and leaves through D1 (face 2 or 4). Correct: an edge that both enters and leaves through D1 has I(e, D1) = 0.
- **Step 3 (all four signs flip).** Correct. Each β is affine along the edge, so:
  - The entry face i has β_i < 0 at P, and β_i rises through the interior to > 0 at Q.
  - The exit face j does the reverse.
  - At Q the next edge must enter by a face negative at Q, so by ī. Since β_ī is positive inside and negative at Q, it is decreasing, so β_ī(P) > 0.
  - The same argument at P gives the flip of β_j̄.
- **Step 4 (alternation).** Correct. P has negatives {i, j̄}, Q has {ī, j}, and the pattern alternates, so n is even. The relabelling 2↔4 is legitimate: it reverses A, but D1 and D2 as sets of faces are unchanged, and nothing after step 2 uses orientation. The entry and exit faces of G→G′ (1, 4) and G′→G (3, 2) are correct.
- **Step 5 (ρ = β2/β1).** Both inequalities are correct in direction:
  - On G→G′, entering via β1 = 0 means t2 ≤ t1, i.e. |p2|/(|p2| + q2) ≤ |p1|/(|p1| + q1). This is equivalent to |p2|/|p1| ≤ q2/q1.
  - On G′→G, leaving via β2 = 0 means t2 ≤ t1, which gives ρ(Q) ≤ ρ(P′).
  - Equality means B passes through β1 = β2 = 0 inside the closed Tet, i.e. through A's edge v3v4. So the inequality is strict for disjoint A, B.
- **General position.** Perturbing A, or B, keeps lk and disjointness, so assuming general position is legitimate. Planar A is covered the same way.
- **Simplicity of B.** The proof never uses that B is simple. So it bounds every closed polygonal walk, which is what the tests below exploit.

Numerical tests (none found |lk| = n):
- **Digraph test (`m4test.py`).** The theorem is equivalent to: on any point set, the digraph of segments with I(e, D1) = +1 (or −1) is acyclic. I tested 160 quadrilaterals of 4 kinds (random, flat, near-collinear "thin", symmetric skew), with 250–500 integer points (box, near-A, mixed), all exact. No cycle was found. The per-length max over closed walks was exactly k − 1 for every k = 3..10.
- **Joint hill-climb (`climb4.py`).** 1848 climbs over (A, B) for n = 3..10. The best values were n − 1 for n ≤ 7, and never n.
- **Adversarial climb (`climb4adv.py`).** Exact rational climbs started from the n − 1 recipe examples, 4200 moves for each n = 4..10. None reached n.

## Conjecture R predictions

R: |lk| ≤ ½ min(⌊m/2⌋n, m⌊n/2⌋), minus 1 when m and n are both even.

- **R implies (B):** ½⌊m/2⌋n ≤ mn/4.
- **(5,n):** the bound is n for n ≥ 4, and 2 at n = 3. At (5,9) it predicts 9, so K10 is UNSAT. At (5,5) it allows 5, while the SAT maximum is 4; R allows slack in the odd/odd case.
- **Known values checked against R, all consistent:**
  - Abstract SAT maxima: (4,4) 3, (4,5) 4, (4,6) 5, (4,7) 6, (4,8) 7, (5,5) 4, (5,6) 6, (6,6) 8.
  - Theorem 2: (4,n) = n − 1.
  - The P560 family, 6..13: R equals the value at n = 6 and n = 8..13; at n = 7 R allows 7 against the observed 6.
  - Real best values: (7,7) 9 ≤ 10, (7,8) 12 = 12, (8,8) 15 = 15.
  - My mn/4 − 1 constructions equal R exactly.

## Errors

- **E1 (minor, sign).**
  - Step 1 writes I(e, D1) − I(e, D2) = χ(end) − χ(start). Under Lemma 1's own convention (entering −1, leaving +1) it is χ(start) − χ(end). This is harmless, since only "= 0" is used.
  - Cor. 1a's "D1 outward" is a choice of orientation of A, i.e. WLOG; it should say so.
- **E2 (minor, Cor. 1b).** "Bounds a disc of hull faces" is right in general position: no 4 coplanar vertices, so every boundary edge is a hull edge, and Jordan–Schoenflies on ∂K ≅ S² applies. In degenerate position the disc is a union of pieces of faces, and Lemma 1 still applies. One of the two complementary discs, oriented outward, has boundary +A. The other gives −A, and either one works for |I| ≤ 1.
- **E3 (minor, recipe).** For k ≥ 2 the star {n/k} is self-intersecting, so the recipe's B is not embedded as stated. A tiny out-of-plane perturbation of B's vertices fixes this without changing lk; I used 10⁻⁴. The zigzag also needs this check, which my examples passed. The recipe is marked SKETCH, but it is effectively a proof once the perturbation remark is added.
- **E4 (medium, even-m sketch).** "The maximal and minimal faces are disjoint convex sets" is false. Winding-level regions need not be convex, and the unbounded w = 0 face never is. Fable's own (4, odd n) recipe puts x2 and x4 in the outer face, with x2x4 passing through the centre, and reaches 2⌊n/2⌋ with no −1 penalty. So the claimed planar-B bound (m/2)⌊n/2⌋ − 1 for even m is contradicted for odd n, and it is unproved for even n.
- **E5 (medium, over-claim).** Several statements need the upper bound mn/4 − 1 for even/even sizes, which is proved only at m = 4:
  - "r_m = m/4 for even m";
  - "the bound itself is missed by exactly 1".

  The lower side does hold. My construction (`eveneven.py`) is a zigzag B with n = 2k and windings (k − 1, −1, 0), with A having m/2 plus-crossings near 0, m/2 − 1 minus-crossings at w = −1 and one at w = 0, solved through the T-identity. It gives mn/4 − 1 exactly, so the constant 1/4 is asymptotically sharp, which was already implied by earlier structured pairs.
- **E6 (minor, labels).** The hull claim is correct only with 0-indexed labels:
  - The hull has 6 faces and 9 edges; the only non-hull pair is (3, 4), 0-indexed.
  - The hull-degree-3 apexes are A[3] = (−3/50, −3/50, −4/25) and A[4] = (−69/100, −33/100, 43/100).
  - Edge A[3]A[4] is the one edge of A that is not on the hull.
  - In Fable's 1-indexed v1..v5 these are v4 and v5. It is case (i).
- **E7 (minor, session record P560).** "Exact |lk| (5,n) = 6, 6, 8, …" reads as maxima. The pairs themselves are exact, but the values are lower bounds for max(5,n) and for this pentagon's own maximum. Two further claims are extrapolations:
  - "H\* fails at every odd n ≥ 9" is shown only at 9, 11 and 13;
  - "(B) holds" holds only for these examples.
- **E8 (minor, Fable §4).** The refutation of the "obvious guess" relies on (5,5) K5 UNSAT, whose proof check is still pending.
- **E9 (minor, Fable §2/§7).** "(4,n) at K = n must be UNSAT, as a regression test for the encoding" does not follow. The theorem is about real configurations, and the SAT is an abstract superset. A SAT answer there would not show an encoder bug. The observed UNSAT at n = 7 and 8 is extra evidence that the bound also holds abstractly.
- **E10 (info).** The following are unproved or unchecked:
  - §5 "thin-bundle limit PROVED" gives no argument;
  - the s\*(Q) threshold sketch;
  - "P3-type potential, not a local block scheme", which is rhetoric.

## Over-claims

- **Fable:**
  - E4 and E5;
  - "§2 … lower bound by an explicit recipe" needs E3;
  - the regression-test logic (E9);
  - thin-bundle "PROVED" (E10).

  The main theorem, Lemma 1 and its corollaries, the planar identity, the winding range and the m = 5 bound are fine.
- **Session record:**
  - P560 wording (E7);
  - P563's "v3, v4" (E6);
  - "Fable claims max(4,n) = n − 1 proved" is now confirmed by this review.

## Not checked

- The DRAT proofs.
- (5,5) K5, (5,9) K10, and the (7,8) and (8,8) SAT runs.
- Fable's §5 threshold sketch.
- The general-m form of the even/even construction is verified only at the 10 listed sizes. The argument looks general but is not written.
- No upper bound for the P560 pentagon beyond the sampled Karp mean of 1.0.

## Files (`/home/claude/review62/work/`)

- `lk.py`: exact lk (fan, projections), simplicity and disjointness tests, Gauss integral.
- `fanint.py`: vectorised exact fan weights, cycle test, max-plus, Karp.
- `item1.py`, `hull.py`, `pentkarp.py`, `pentkarp2.py` and its log: items 1 and 3.
- `m4test.py`, `m4big.log`, `climb4.py`, `climb4.log`, `climb4adv.py`, `fancheck.py`: tests of Theorem 2.
- `lower4.py`, `lower4_examples.json`, `eveneven.py`: lower-bound constructions.
- `satrun.py`, `sat.log`, `sat48_c195.log`, `sat48_mc.log`, `sat47_mc.log`: SAT runs.
