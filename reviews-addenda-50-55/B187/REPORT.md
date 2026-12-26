# REPORT B187: review of route 5 (dips) and route 2 (circle form, inscribed shapes). 2026-12-24
Reader: Claude, fresh, wrote none of the claims. No human has read this. Own statements below are UNREVIEWED. Only the files of this folder were read. Computing: under 2 minutes, one process.

## 1. Result in five lines
1. Route 5: the main lemmas (X, X1, X2, bottom, climb, X3, P) are right; I derived each again. My own exact program gives the same numbers on the leaning family.
2. Route 5, two repairs that matter: Remark Z is false "word for word" (Theorem A fails for full lines, exact example), and the "weighted form" in its section 5 is false as written (exact example).
3. Route 2: K, the angle sum, I1 to I5 and the power formula D are right, I with small repairs.
4. Route 2, wrong: the guess that points on two skew lines plus hubs give only O(n) members. Nested scales give at least 11778 members on 5350 points, all on a round sphere, growing like n log n (exact to that size).
5. The verdict "every plan has a step equal to the goal" is right for plans A and C, wrong for plan B. (2C), M3 = o(n^2) and (LOW*) stay open.

## 2. Checkpoint: not applicable (review). Both asked checks are done (section 4).

## 3. Verdicts
### Route 5
| claim | verdict | how checked |
|---|---|---|
| Lemma X | CORRECT | derived again (slopes of W on its dip fill an interval that contains the slope of H at x; same for Y; the four slopes at x span kappa2top*mu) + own exact code |
| X1, X2 | CORRECT | derived; kappa2top = kappa2bot + t_W + t_Y, kappa2bot > 0 |
| Bottom lemma | CORRECT | derived, both orders of the walls |
| Climb inequality | CORRECT | derived, both cases; only the end on the climb side must be complete. Exact: 12, 36, 80, 150, 392 bottoms, 0 failures |
| X3 | CORRECT | derived (K = lower bound for kappa2) |
| Lemma P | CORRECT | trivial; say "open segments" (walls of one fan share end points) |
| **Remark Z** | **CORRECT AFTER REPAIR** | line "hold there word for word" is false, see 4.2 |
| **Weighted form, section 5** | **WRONG as written** | see 4.1. Not used elsewhere |
| Chain argument (3/4 K M, factor 3, O((1+qR)n) long or heavy dips) | CORRECT for one sign and complete dips | derived |
| E-lean counts | CORRECT, one formula to repair | reproduced for f = 3, 4, 5, 6, 8. "min = n*min(k, g-1)" is not an equality: exact is min((n-g)k, (n-1)(g-1)), e.g. 45 and not 48 for n = 16 |
| Why it stops at n^(3/2) | CORRECT for this family | a horizontal P'-wall meets one steep P-wall per gap, every one of its dips contains one: at most g-1 dips. That a bounded-jump version also stays at n^(3/2) is a GUESS, as marked |
| Pattern G | GUESS, only read | its P-lines cross each other, so the bends and heights must be counted again after the repair of Z |
| MI-5 | OPEN; NOT SHOWN TO BE ENOUGH | it counts P'-dips that contain a paid P-bottom. Many P-dips can have their bottoms in one P'-dip, and P'-dips without such a bottom are not counted. A line "MI-5 gives o(n^2) members" is missing. "By Z, no inequality that holds for every line arrangement can give it" rests on G, so it is a GUESS |

### Route 2
| claim | verdict | how checked |
|---|---|---|
| K (a), (b), (c), (d) | CORRECT | derived + own exact example. Repair of wording: flips are of type 2-2, but also 1-3 and 3-1 (seen in the example). "At most one new triangle in a family" stays true, since any two new triangles share an edge |
| "K also holds one dimension higher, where the claim is false" | CORRECT | derived; own exact family in 5-space: 760 edge-disjoint triangular faces on 80 points, share 0.119 of n^2 (check/one_dimension_more.py) |
| Angle sum | CORRECT, quoted correctly | derived: a random projection to 3-space keeps a face with chance 2*gamma; a shadow has at most 2n-4 triangles |
| I1 | CORRECT AFTER REPAIR | "any finite set" must be "at least 3 different points" (standard fact, not derived) |
| I2, I3 | CORRECT | derived |
| I4 | CORRECT AFTER REPAIR | one line missing: triples (z,z,z) with z NOT an atom have nu-mass 0, because the pair marginals are absolutely continuous to mu x mu. L21 is quoted correctly |
| I5 | CORRECT AFTER REPAIR | "flat case" says only that almost all points are near the great sphere. First delete the o(n) far points (costs o(n^2) members). Directions with negative first coefficient give farthest-point diagrams too |
| D, formula, min F, area >= pi*sqrt(z(1-z)) | CORRECT | derived; the extra term (1-z)ds^2 + z dt^2 >= 0 only enlarges the hole |
| **D, consequence "O(n) for this construction" (GUESS), and result line 4 "only linearly many faces"** | **WRONG** | exact counterexample, see 4.4. Holes are never small and round in (S,T) units, but on unevenly spaced lines they are small in numbers of points |
| Checkpoint FAILED | right | but see 4.5 for the reason given |

Quoted facts: R1, R3, R31, L12, L13, L19, L21, L46, B161, P654 Prop 4c, P680c 3.2 and Theorem A' are quoted correctly from the pages I have. NOT checkable here: the exact bound "2 kappa rho n + C(n + N_U), both signs" for R34 (the table in my folder only says o(n^2)), A11, P680a Lemma 2.

## 4. Proofs and data
### 4.1 Lemma X on the leaning family (check/leaning_check.py f, exact; family rebuilt from the formulas in P684)
| n | P-dips / P'-dips | crossings tested | violations | smallest ratio | weighted sum (claimed <= 0) |
|---|---|---|---|---|---|
| 9 | 18 / 16 | 24 | 0 | 2.70 | +2.1e-8 |
| 16 | 48 / 45 | 60 | 0 | 2.62 | +6.6e-9 |
| 25 | 100 / 96 | 192 | 0 | 2.57 | +3.5e-9 |
| 36 | 180 / 175 | 374 | 0 | 2.54 | +1.6e-9 |
| 64 | 448 / 441 | 1274 | 0 | 2.50 | +5.7e-10 |

Every P'-dip has exactly one steep crossing; one between-group wall pays (rounded) all of every climb; jump ratio 300n. All agree with route 5.
**Weighted form.** Summing X with weights t_W t_Y turns Bend_W(J) into Sum mu*Delta(J) only if EVERY crossing of J lies in complete dips of both walls. Here many do not (65 for n = 16), and the sum is positive. Repair: add that hypothesis or drop the line.
### 4.2 Remark Z: exact counterexample to "word for word" (check/zonotope_check.py)
The proof of Theorem A uses that the own-fan cell above W is the same all along W. A full line is crossed by lines of its own fan, so this fails.
Example: W is h = 0 (P-line, jump 1/1000); P'-lines of slope 1 through (2i, 0), P-lines of slope -1 through (2i+1, 0), i = 0..29, all jumps 1; all P x P' crossings have one sign. The heights above W are only 1/2 and 3/2. A convex hub polygon with one side over each integer makes W dip 60 times, once per crossing, and all 60 dips are shallow (M <= 3 rho). Theorem A would allow at most log2(3) = 1.6 shallow dips.
**Repair.** Either a wall is one edge of the arrangement: then everything holds, but there are about m^2 walls. Or a wall is a full line: then the dip identity, X, bottom and climb hold if crossings with lines of BOTH fans are counted (the payer or the bottom may be an own-fan crossing), and the decay and Theorem A are lost.
Consequence: result line 4 of route 5 ("every inequality in hand also holds for full lines") is too strong. Theorem A already uses that walls of one fan do not cross. That planarity must be used stays plausible.
### 4.3 Lifetime sum of K (check/circle_check.py, n = 9 whole-number points in 4-space)
21 tetrahedra, 42 triangular faces. Exact lower triangulations in all 21 arcs show exactly these 42 triangles, each on exactly its predicted arc. Sum of lifetimes 39.117874742 = integral 39.117874742 <= 81.7; longest lifetime 2.95 < pi. Changes: 17 of type 2-2, 2 of type 1-3, 2 of type 3-1. (Combinatorics exact, angles rounded.)
### 4.4 Two skew lines plus hubs: more than linear (check/two_lines_nested.py m)
Construction: N = 2^m equally spaced points on L1 in [0,1]. Level l = 0, 1, ..., L-1 (L = m-3) has 2^l hubs over the odd multiples of 2^-(l+1), with T0 = 256^(L-l), and z chosen so that the hole of the hub is an ellipse of half-width 0.75*2^-(l+1) in S and half-height about T0 in T. Its own rows lie on L2 in (T0, 2T0), about 1.5N/2^(l+1) of them, spaced so that the upper arc of the ellipse passes a new row and a new column each time.
Why it works: at the rows of level l the holes of higher levels are only thin slivers (half-width factor about 2/sqrt(256) per level), and they stand between the holes of level l. So every level yields about 0.75N members, while rows and hubs of all levels together number O(N).
| points n | 70 | 152 | 318 | 652 | 1322 | 2664 | 5350 |
|---|---|---|---|---|---|---|---|
| edge-disjoint members | 42 | 130 | 354 | 898 | 2178 | 5122 | 11778 |
| members / n | 0.60 | 0.86 | 1.11 | 1.38 | 1.65 | 1.92 | 2.20 |

Status: EXACT for these sizes (each member has a sphere with all other points strictly outside, hubs included; all three kinds of pairs distinct). For n <= 652 a second test puts the points on the round 3-sphere and finds an exact supporting plane for every member (check/on_round_sphere.py). Growth n log n for all n: hand sketch above, UNREVIEWED.
So inscribed shapes reach at least order n log n (sketch), and "first search for any superlinear family" (route 2, next step 1) is answered. Whether they reach n^(3/2) or stay o(n^2) is OPEN. The formula in D does not exclude it.
### 4.5 Is the verdict on proof plans right?
- **Plan A: right.** (2C) gives A6 trivially (call every member an exception), and A5 + A6 give (2C). (A5 for both signs taken as quoted.)
- **Plan C: right after repair.** "A sub-configuration of larger density" contradicts the definition of c only if the sizes of the sub-configurations go to infinity and the gain does not go to 0. Say so; small sub-configurations may be denser without any contradiction.
- **Plan B: WRONG.** NOTES, skeleton B, says that "M3 = o(n^2) implies (2C)" is "not weaker than (2C)" because its conclusion is the goal. It is the other way round: (2C) implies this implication, so it is weaker or equal. Plan B has two open steps, M3 = o(n^2) and the implication. Together they give the goal; neither is known to be equal to it. The covering step inside M3 is equal to M3 = o(n^2), not to (2C). So "every skeleton has a step equivalent to (2C)" must be cut to plans A and C. The same holds for a split of U3 by sign: two parts, neither known to be the goal.
- **The test itself says little.** If known facts plus ONE missing step give the goal, that step is always at least as strong as the goal; if it also follows from the goal it is equivalent. This happens for every plan with one gap, also for good ones. It does not show that the step is as hard as the goal. A useful test asks whether a plan splits the goal into parts of which none alone is known to give it.

## 5. What does not work, not checked
Not checked: Pattern G beyond reading; E1 numbers except f = 4 (same counts: 60 crossings, 36 bottoms, payer jump 3 times); staircase and random runs of route 5; the FLOAT tables of route 2; the conformal barycenter theorem. Route 5's files families.py, lemmaX.py, walls_and_dips.py, lemmaP_check.py, dips_per_wall.py are missing in the claim folder, so its code was not re-run; my code is separate.

## 6. Next step
1. Route 5: repair Z and the weighted form; prove or drop "MI-5 is enough"; rebuild pattern G with own-fan crossings counted.
2. Route 2: correct D and result line 4; correct the verdict on plan B; then ask whether inscribed shapes can reach n^(3/2).
How to run: python3 -I check/leaning_check.py f; check/zonotope_check.py; check/circle_check.py; check/two_lines_nested.py m (m = 5..11); check/on_round_sphere.py m; check/one_dimension_more.py.
