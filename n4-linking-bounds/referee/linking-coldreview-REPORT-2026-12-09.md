# Cold review report — "rung laws as linking bounds" (package linking-review-2026-12-09)

Referee: Claude Fable 5.2, cold session, 2026-12-09. Everything below was recomputed with my own code (folder `scripts/` in the zip) unless marked otherwise. No package script was executed; the package's code was read, and its JSON witness file was used as data.

## Verdicts

| Claim | Verdict | One line |
|---|---|---|
| C1 fan identity | CONFIRMED | 1,080,000 cells, 0 mismatches, sign included; proof correct |
| C2 tetrahedron lemma | CONFIRMED | 400,000 real cases, 0 violations; 3,840 sign maps, 0 failures |
| C3 round trip | CONFIRMED | 60,000 triples, 0 mismatches; the bound j+1 is sharp (examples found) |
| C4 planar theorem | CONFIRMED WITH FIXES | proof correct; hypotheses and the sign of the flat rule need restating |
| C5 cyclic gains = lk | CONFIRMED WITH FIXES | exact, with sign, once the convention is fixed (stated below) |
| C6 hexagon corollary | CONFIRMED WITH FIXES | the bound floor(3m/2) holds; it is never attained for m = 3..11; the true maximum for m = 3..8 is floor(3m/2) − 1 |
| C7 witnesses | CONFIRMED | all five patterns reproduce; witnesses are robust |
| C8 negative result | CONFIRMED | all counts and verdicts reproduce; "certificate" is correct in a limited sense |

I could not break C6. The most useful new fact from this review: for the hexagon the real maximum of |lk| found by search equals an upper bound I get from SAT for every m = 3..8, and that common value is floor(3m/2) − 1 = 3, 5, 6, 8, 9, 11. These maxima are reached by polygons in R^3 as well.

## C1 — fan identity: CONFIRMED

Own sink test from the definition; own piercing test by a direct 4×4 solve (y = a·u + b·v + c·w + d·x; piercing iff a, b, c > 0 and d < 0; sign = sign det(u, v, w, y)).

- 1,080,000 cells in three families (Gaussian; clustered base; nearly flat base), 360,000 each. Joint counts (sink sign, piercing sign): (0,0) 1,034,234; (+,+) 22,916; (−,−) 22,850. Mismatches: 0.
- Proof checked. Sink of sign g ⇔ Cramer coefficients of A_0 in the basis (A_i, A_{i+1}, J, K) all negative ⇔ A_0 + a·A_i + b·A_{i+1} + c·J + d·K = 0 with a, b, c, d > 0. Sign: g = −sign det(A_0, A_i, A_{i+1}, K).
- Wording only: the proof says "substitute K"; the substitution that gives the sign in one line is J. "F is a disc" should read "F is the cone over A from A_0, a 2-chain with boundary A" (it need not be embedded; only the chain is used).

## C2 — tetrahedron lemma: CONFIRMED

- Real vectors: 200,000 random cases, 0 violations (19,925 with nonzero right side), and 0 cases of the opposite sign. A second 200,000 with y forced inside cone T: 0 violations (187,578 nonzero).
- Chirotope form, own enumeration: 15 three-term relations on a 6-set; 3,840 of 32,768 sign maps satisfy them; the lemma holds on 3,840, fails on 0; nonzero right side on 384. Control: among the 28,928 maps that violate GP the identity fails on 8,448, so the test has teeth. 20,000 random real 6-point configurations gave 3,810 distinct chirotopes, all among the 3,840.
- For which T the lemma is available in a relaxation: exactly those base tetrahedra T for which all 15 relations of the 6-set T ∪ {J, K} are present, because every sign the lemma uses lies in that 6-set. For the rung-2 relaxation R (relations on {0,1,2,3,4} ∪ {J,K}) these are the 5 tetrahedra inside {0,1,2,3,4}; no tetrahedron containing vertex 5. For `window3()` of p296_lib.py (7-set {0..6} ∪ {J,K} plus the 6-sets 0167JK and 0567JK) these are the 35 tetrahedra inside {0..6} plus 0167 and 0567: 37 of 70. (Dropping any single one of the 15 relations still leaves the lemma true, so the condition is sufficient, not shown minimal.)

## C3 — round trip: CONFIRMED

- n = 4, 6, 8: 20,000 triples each, 0 mismatches, with l counted by my piercing test (sign det(−J, −K, −L, A_{v+1})). w(L,J) = −w(J,L): 0 failures.
- Proof of |l| ≤ j+1 checked. An arc shorter than π crosses a great 2-sphere at most once (a linear function changes sign at most once along cone(u, v)); along a closed polygon with no vertex on the sphere the crossings alternate in direction; so at most n/2 = j+1 cross each way.
- The bound is sharp. Explicit triangle + 2c-gon with |l| = c for c = 2, 3, 4, 5, 6, in general position (min |det| over all 4-subsets between 1.2e-5 and 3.0e-3), confirmed by an independent count (join degree). So a triangle and an octagon with |l| = 4 exist. All vertices lie in one open hemisphere, so these are links in R^3 (file `sharp_triangle_examples.json`). Plain random search is weak here: 400,000 Gaussian (triangle, octagon) pairs gave at most |l| = 3.

## C4 — planar theorem: CONFIRMED WITH FIXES

Proof, line by line: correct.
- D is defined only up to an additive constant (a 2-chain on S with boundary A is unique up to multiples of [S]); this does not matter because B crosses S equally often in each direction.
- B crosses S an even number 2c ≤ m of times; pairing consecutive crossings gives lk = Σ (D(y) − D(y′)); each difference is the signed number of crossings of A with an arc of the great circle through y′, y; A crosses that circle at most n times, alternately, so at most floor(n/2) one way. Hence |lk| ≤ c·floor(n/2) ≤ floor(m/2)·floor(n/2).

Fixes.
1. Hypotheses. The Setting demands that every 4 vectors be independent, which a planar A violates. Corrected statement: *Let A be an n-gon (n ≥ 3) whose vertices lie on a great 2-sphere S, consecutive vertices not antipodal, and B an m-gon disjoint from A with no vertex on S. Then |lk(A, B)| ≤ floor(m/2)·floor(n/2).* (Degenerate positions of the auxiliary great circles are removed by a small move of B, which does not change lk.)
2. Sign of the flat rule. The rule "gain(N→S) = −D(−x), gain(S→N) = +D(−x)" is true only for one orientation of the frame in which D is computed. With a basis (b1, b2, b3) of the hyperplane and normal ν such that det(b1, b2, b3, ν) > 0, and "north" = positive ν, the limit rule is gain(N→S) = +D(−x), gain(S→N) = −D(−x). The package's check passes because numpy's SVD frame for that base happens to have determinant −1 (I checked: −1). The corollary (the bound j·ceil(k/2) + floor(k/2)) does not depend on this sign.

Numbers.
- Flat rule with my code, 20,000 columns per line, exceptions to the correctly oriented rule: package base 12 (eps = 1e-3) and 1 (1e-4); mirrored base 13 and 1; three random planar octagons 9/0, 13/1, 37/4; a random planar hexagon 8/1. The exception rate falls in proportion to eps, as a limit statement should. The rule as written in CLAIMS.md, in a positively oriented frame, fails on 3,224 of 20,000.
- Random test of the bound: 216,000 pairs (planar n-gons, n = 4..9, random and star-shaped; m-gons, m = 3..8, random and zigzag), lk by the join degree at two random points (agreeing in all cases): 0 violations.
- Adversarial search (annealing, 1,000 chains per case). Largest |lk| found / bound:

| n \ m | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|
| 4 | 2/2 | 3/4 | 4/4 | 5/6 | 6/6 | 7/8 |
| 5 | 2/2 | 4/4 | 4/4 | 6/6 | 6/6 | 8/8 |
| 6 | 3/3 | 5/6 | 6/6 | 8/9 | 9/9 | 11/12 |
| 7 | 3/3 | 6/6 | 6/6 | 9/9 | 9/9 | 12/12 |
| 8 | 4/4 | 7/8 | 8/8 | 11/12 | 12/12 | 15/16 |
| 9 | 4/4 | 8/8 | 8/8 | 12/12 | 12/12 | 16/16 |

So C4 is attained whenever m or n is odd, and missed by exactly one when both are even, in every case tested. For (n, m) = (4, 3..8) and (6, 3..8) the missing unit is real: my SAT bound for arbitrary (not only planar) n-gons gives the same numbers (see C6).

## C5 — cyclic gains = linking number: CONFIRMED WITH FIXES

Precise statement. Orient S^3 as the boundary of the unit ball: a tangent frame (t1, t2, t3) at x is positive iff det(x, t1, t2, t3) > 0. For disjoint oriented polygons A, C let lk(A, C) be the intersection number of C with the fan F_A = Σ (A_0, A_i, A_{i+1}), a point counted +1 when (orientation of the triangle, direction of C) is a positive frame. Then for every n-gon A and m-gon B in general position

  Σ_q w(B_q, B_{q+1}) = lk(A, −B) = Σ_{i,q} chi(A_i, A_{i+1}, B_q, B_{q+1}) · [p ∈ cone(A_i, A_{i+1}, B_q, B_{q+1})]  for every generic p.

The last sum is the degree at p of the join map A ∗ B → S^3; taking p = −A_0 turns it into the sink count, which is a one-line proof of C5. In the chart x ↦ (x1, x2, x3)/x4 of the hemisphere x4 > 0 this lk is MINUS the classical right-handed linking number. Also lk(A, −B) = lk(−A, B), but it is not lk(A, B).

Checks, none using sinks or fans from A_0 or B_1:
- 12,600 pairs (n = 4, 6, 8; m = 3..8; 700 each, half Gaussian, half two jittered orthogonal great circles): cyclic gain sum ≠ join degree in 0 cases; join degree at two different random points differs in 0 cases.
- 3,000 pairs with A and −B in one hemisphere, classical signed crossing count of a random planar projection in R^3: gain sum = −lk_R3 in 3,000 of 3,000 (1,157 with lk ≠ 0).

## C6 — hexagon corollary: CONFIRMED WITH FIXES

### (i) What the rung-2 middle law says (from reading p247_chain.py and p295_registers.py)

- Objects. State = (a sign map on the fifteen 4-subsets of {0,1,2,3,4,J} satisfying all 3-term GP relations of that 6-set, a free bit β_J). Labels 0..4 are base vertices, J = 10 and K = 11 are consecutive columns, ordered 0 < … < 4 < J < K; chi of an unsorted tuple is the stored sign times the permutation sign.
- Step = a sign map on the thirty-five 4-subsets of {0,1,2,3,4,J,K} satisfying all 3-term GP relations of that 7-set; the new state is its restriction to {0..4, K} with K renamed J.
- Weight = signed sinks of the cells (i, i+1, J, K), i = 1, 2, 3, seen from vertex 0, exactly as in CLAIMS.md, plus 1 if chi(0,4,J,K) = +, β_J = +, β_K = −. That last term is the row-4 cell (4, 5, J, K): β_X stands for chi(0,4,5,X); the three literals are those of a POSITIVE sink that do not involve chi(4,5,J,K) and chi(0,5,J,K); a negative row-4 sink is counted 0 instead of −1. Vertex 5 appears nowhere else. So the weight is one-directional and can only overestimate.
- "Free left context" = every state is allowed as a start with value 0 (f = 0 on all 7,680 states in p295).
- Does it bound an arbitrary real sequence? Yes. For real A_0..A_5 and real columns c_0, c_1, …, with all determinants involved nonzero, the chirotope of (A_0..A_4, c_t) with β_t = chi(A_0, A_4, A_5, c_t) is a state, consecutive columns give a step, and the true gain w(c_{t−1}, c_t) over rows 1..4 is at most the step weight. I derived the row-4 literals by hand and checked all of this numerically (below).
- Not runnable as shipped: p229_edge_king.py imports `p226_cyclic_colouring` (absent) and networkx; p295 points at a `p231` folder. I did not run the context scripts; I rebuilt the chain instead.

### Own rebuild of the chain (numpy, no SAT, no package code)

3,840 six-point states; 3,486,720 seven-point extensions; 460,800 state pairs; 1,843,200 chain entries (weights −2: 84, −1: 47,634, 0: 1,301,874, 1: 467,874, 2: 25,734). All three counts equal the numbers quoted in the package. Free-start maximum for k = 1..12: 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19 = floor((3k+2)/2). Two-register fixed point in units 2w − 3: reached after 6 sweeps, max O = 1, max E = 2. Hence the law holds for every k in the relaxation. (I checked the potential on the full 7,680-state chain; I did not check the "seven signs" quotient, which the law does not need.)

Real data against my chain: 300,000 real steps (random and nearly flat hexagons): transition missing 0; real gain > chain weight 0; potential inequality violated 0. Chain weight minus real gain: 0 in 206,438, 1 in 80,900, 2 in 12,493, 3 in 169. Row 4 (real sink value, relaxed literal): (−1, 0) 9,372; (0, 0) 253,382; (0, 1) 28,005; (1, 1) 9,241 — never a real +1 with literal 0.

### (ii) Own SAT encoder

- Relaxation R (GP on each 7-set {0..4, c_{t−1}, c_t}, exact sinks rows 1..3, relaxed row 4, free β): max gain for k = 1..8 is 2, 4, 5, 7, 8, 10, 11, 13 (SAT at the value, UNSAT one above).
- All 3-term GP relations on all points {0..5, c_0..c_k}, exact signed sinks in all four rows: k = 1..6 gives 2, 4, 5, 7, 8, 10. So the window law is tight even for full uniform chirotopes.
- Real vectors, own light search: gains 2, 4, 5 found for k = 1, 2, 3 (law attained); for k = 4, 5, 6 my search reached only 5, 6, 6 against 7, 8, 10 — a weak search, not evidence either way.

### (iii) Passage to closed polygons

Correct. Run r times round the columns B_0..B_{m−1}: only the determinants of {A_0..A_5, B_q, B_{q+1}} are used; by C5 the total is r·lk(A, −B) ≤ floor((3rm+2)/2), so lk ≤ 3m/2 + 1/r for all r, so lk ≤ floor(3m/2). A reflection of R^4 maps hexagons to hexagons, m-gons to m-gons and negates lk, which gives the lower bound. −B ranges over all m-gons as B does. Central projection sends segments of R^3 to arcs shorter than π in an open hemisphere, so polygons in R^3 are covered.

Fix (hypothesis): general position is needed only for the proof. Since lk is unchanged by small moves that keep the polygons disjoint, the corrected statement is: *for every geodesic hexagon A and every m-gon B on S^3 with A ∩ B = ∅, |lk(A, B)| ≤ floor(3m/2).*

### (iv) Attempt to break C6

Annealing on the integer linking number (2,000 chains, three stages, lk recounted for the best configuration by the join degree at three fresh points and by a fan count). Largest |lk| found:

| m | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|
| found, hexagon on S^3 | 3 | 5 | 6 | 8 | 9 | 11 |
| found, hexagon and m-gon in R^3 | 3 | 5 | 6 | 8 | 9 | 11 |
| C6 bound floor(3m/2) | 4 | 6 | 7 | 9 | 10 | 12 |
| trivial 3(m−2) | 3 | 6 | 9 | 12 | 15 | 18 |

C6 was never exceeded and never attained. Nearly every chain ends at the same value (for m ≤ 7 all 2,000), which suggests these are the true maxima.

Extra check that settles attainment for small m: closed m-gon of columns, all 3-term GP relations on all 6+m points, exact sinks, maximise the cyclic gain by SAT. Result for m = 3..11: 3, 5, 6, 8, 9, 11, 12, 14, 15 = floor(3m/2) − 1 (SAT at the value, UNSAT one above). Every real general-position pair gives such a sign map, so, subject to the correctness of this one encoder (it reproduces all window maxima above and matches the real search exactly), **|lk(hexagon, m-gon)| ≤ floor(3m/2) − 1 for m = 3..11, with equality attained for m = 3..8, also in R^3.** Witness coordinates: `c6_break_n6.json` (S^3) and `c6_break_R3_n6.json` (R^3). The same SAT for other bases: quadrilateral, m = 3..10: 2, 3, 4, 5, 6, 7, 8, 9; octagon, m = 3..6: 4, 7, 8, 11. All these fit one formula, floor(n/2)·floor(m/2) − [m and n both even].

Remarks on the statement of C6: for m = 3 it is weaker than the trivial 3(m−2) = 3, and for m = 4 it equals it; this should be said. "mn/4 as a goal": in every case tested with m and n both even the maximum is mn/4 − 1.

## C7 — witnesses: CONFIRMED

All five configurations reproduce with my sink test: 3 3 → `.+.+.+|+.+.+.` (6); the three 3 1 3 variants `+.+.+.|.+-+-+|+.+.+.`, `+.+.+.|...+-+|+.+.+.`, `+.+.+.|.....+|+.+.+.` (7 each); k5 → `+.+.+.|.+-+-+|+.+.+.|.+-+-+|+.+.+.` (11). Vectors are unit to 4 decimals. Smallest |det| over all 4-subsets: 8.04e-4, 4.96e-4, 2.08e-3, 1.05e-3 (equal to the stored values) and 1.64e-4 for k5 (no stored value); overall minimum 1.64e-4. The determinants that decide the patterns are larger: minima 1.05e-1, 1.81e-3, 7.66e-3, 6.03e-2, 7.77e-2. Each pattern survived 200 of 200 random perturbations at relative size 1e-6, 1e-5, 1e-4 and 1e-3. The witnesses are robustly in general position. Own witness for 3 1 3: not found (a light search reached total 6, pattern `+..+.+|......|+..+.+`); optional item, not pursued.

## C8 — negative result: CONFIRMED

Own gain matrix (validated on 20,000 pairs against the direct sink test, 0 mismatches), own state classes, own potential search; only the sampling recipe (seed 3172) was taken from the package. N = 6,006; 2,167 distinct full sign vectors. Verdicts and class counts: each point EXISTS (6,006); six fan signs NO POTENTIAL (28); J13 EXISTS (266); fan + membership of J / −J in the 70 base tetrahedra NO POTENTIAL (401); all 56 signs EXISTS (2,167). All equal to the log.

Runaway walk for the tetrahedron-membership state: class 272 → 95 → 272 → 0, realised by the real pairs (point 0 → 1), (21 → 43), (145 → 5145), each of gain 3 (recomputed directly; smallest deciding |det| 1.2e-1, 9.9e-4, 1.1e-3). Three steps give Σ(gain − 2) = 3 against the cap 1, i.e. total 9 against L_3(3) = 7. The consecutive pairs meet in the same state but not at the same point (0 of 2 glue points coincide).

Is "NO POTENTIAL" a certificate? Yes, of this and only this: no pair of registers that depends on that state alone can satisfy the law's inequalities on real points with free start, because every edge used is a real pair. It is not a real path and says nothing against the law. "EXISTS" is sample evidence only, as the package says.

## Literature

I found no source that proves C4, C6, or lk ≤ mn/4 in any generality. What exists is weaker or in a different setting.

For polygons in R^3 the published bound is Hsu's: a link whose components have m and n sticks has lk < mn/2 (Proposition 4.3.1), proved by splitting the Gauss integral over edge pairs; the report names the improvement by a factor 2 as an aim, not a result ([Hsu 2014, CSUSB REU report](https://reuatcsusb.github.io/papers/2014/Hsu14.pdf)). The same report's Proposition 4.1.1 (a triangle linked n times needs at least 2n further sticks) is the n = 3 case of C4 and C3; it leaves open whether 2n sticks suffice, and the examples in C3 above show that they do for n = 2..6. The lower-bound examples with lk close to mn/4 are attributed there to [Jin 1997](https://doi.org/10.1142/S0218216597000170) (not read in full): doubled torus knots, m = n = 2p, lk = p(p−1) = mn/4 − m/2; the configurations found here have mn/4 − 1 for m, n even.

Planar component: the only related published statement I found is for the cubic lattice, where a link with one planar component and linking number n needs at least 4n + 4 sticks ([Adams et al. 2012](https://doi.org/10.1142/S0218216511009935), not read in full). For lattice polygons and thick links the maximal linking number is known up to order of magnitude ([Diao, Ernst and Janse van Rensburg 2002](https://doi.org/10.1142/S0218216502001573), not read in full); that does not bear on fixed edge counts.

C5 is the spherical form of a known formula: for curves in RP^3, lines through a generic point meeting both curves, counted with signs, give twice the linking number ([Viro (Drobotukhina) 2007](https://doi.org/10.1142/S021821650700535X), read as arXiv:math/0405364). I found nothing in the RP^3 / Drobotukhina / Viro line that bounds lk by numbers of edges. A recent count of stick links uses linking matrices but contains no bound of lk by edge numbers ([Kolpakov and Rivin 2026, preprint](https://doi.org/10.48550/arXiv.2608.01277)).

One thing to follow up: Hsu's report quotes a conjecture of Ventura that the (2,2n) torus link needs floor((4n+14)/3) sticks (11 for n = 5). The R^3 witnesses above are 10-stick links with linking number 5 and 14-stick links with linking number 11. I have not identified their link types, so this is a flag, not a claim.

Coverage: Hsu's report and Kolpakov–Rivin reached me as a tool's account or extracted text, not the PDFs themselves, so check an exact statement against the source before quoting it; Jin 1997, Adams et al. 2012 and Diao et al. 2002 were seen only as abstracts or snippets. I did not walk the citations of Jin 1997 or of Hsu's report (the latter is not indexed), and a search of X returned nothing relevant. Preprints from the last few weeks may be missing; I can search arXiv directly if you need them.

## Errors, gaps and overstatements in CLAIMS.md

1. C4: the hypothesis "general position" contradicts a planar A; restate as above. The flat rule's sign depends on an unstated orientation; restate as above.
2. C5: "up to the global orientation convention" should be replaced by the precise statement above; say explicitly that the linked pair is (A, −B), not (A, B).
3. C6: state it for all disjoint pairs; say that floor(3m/2) is not attained for small m and is weaker than the trivial bound at m = 3. The phrase "reviewed 2026-12-08" cannot be checked from the package; the law itself I re-derived independently.
4. C1: "disc" → "2-chain (cone over A)"; "substitute K" → "substitute J".
5. C3: correct as stated; worth adding that j+1 is attained.
6. C8: "certificate" should carry its scope (no potential on that state; not a real path).
7. Package: context scripts are not runnable as shipped (missing `p226_cyclic_colouring.py`, networkx, `p231`); the `k5` record lacks `min_abs_det`; the stored `patterns` strings contain spaces.
8. Not claimed but now visible: every tested maximum equals floor(n/2)·floor(m/2) − [m, n both even], which is stronger than both C4 and C6.

## Reproduced numbers that differ from the package

None of the package's numbers failed to reproduce. The only substantive discrepancy is the sign convention of the flat rule (C4).

## Suggested next step

Aim at the sharper statement that the data now point to: |lk(A, B)| ≤ floor(n/2)·floor(m/2), minus one when both are even. For the hexagon this means removing one unit from C6; the window law cannot do that by itself (it only gives 3m/2 in the limit), so the closed-polygon constraint has to enter — for example a potential on the chain that is periodic in the column index, checked first by the cyclic SAT at m = 12..14. Before that, two cheap items: have a second encoder confirm the cyclic SAT values, and identify the link types of the R^3 witnesses (hexagon + quadrilateral, lk 5).

## Files in the zip

`scripts/reflib.py` (sink, piercing, join degree), `c1_c2_check.py`, `c3_c5_check.py`, `c4_check.py`, `c6_chain_own.py`, `c6_real_vs_chain.py`, `c6_sat.py`, `c6_sat_cyclic.py`, `search.py`, `c6_break.py`, `c6_break_R3.py`, `path_search.py`, `c7_check.py`, `c8_check.py`; results `c6_break_n6.json`, `c6_break_R3_n6.json`, `c6_break_n{4..9}_planar.json`, `real_paths_n6.json`, `real_paths_n8.json`, `sharp_triangle_examples.json`. Scripts are run from the folder that contains `scripts/`; `c7_check.py`, `c8_check.py` and `c4_check.py` take the package path (default set at the top of each). The chain files that `c6_real_vs_chain.py` reads are written by `c6_chain_own.py` to /tmp.
