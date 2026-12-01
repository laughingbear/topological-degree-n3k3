# Referee report, round 2: distance 2 (D1 = Theorem 4) and adjacent pairs (D2)

Independent cold review of `review-pair2-2026-11-30.zip`, 2026-11-30. Every number below comes from my own code (`referee-code-round2-2026-11-30.zip`), written from the definitions in CLAIMS.md. The authors' scripts were run only at the end.

**Bottom line.** I could not break either claim. Both proofs hold line by line, every sign I re-derived agrees with the text, and searches that reliably find the positive controls found no counterexample. What I did find:

- a much shorter proof of the chain lemma in D1 (section 3), with no multipliers;
- one supplied check that tests nothing (`chk1.py`, the "sides" line at distance 2);
- a few editorial slips in RECORD section 3 and in the wording of D2;
- D2 looks non-sharp at odd V ≥ 7 (best value found is 2b − 2).

## 1. Verdicts

| Item | Verdict | Remark |
|---|---|---|
| Inputs (W, A1, A2, C1, C2, Prop. A corrected) | OK to assume | Nothing looks wrong or mis-stated. With the lift C_k = (P_k, 1), C_x = (−X, −1), C_y = (−Y, −1) the identities of Prop. A hold with the printed sign, slot by slot (1,200 configurations). |
| **D1 = Theorem 4** | **CONFIRMED** | No mathematical correction. Editorial fixes in 2.1. Shorter proof in section 3. |
| **D2** | **CONFIRMED** | No mathematical correction. One wording fix in 2.2. Appears not sharp at odd V ≥ 7. |

"Confirmed" means I read every step, re-derived every sign, could not break it, and a search that finds the controls found nothing. It is not a formal verification.

## 2. Corrections (all minor)

### 2.1 D1, RECORD section 3
- The recursion M_{2j} := (r_{2j−1}/r_{2j}) M_{2j−1} is only meaningful for 2j ≤ n − 1; at 2j = n + 1 = 2b it clashes with M_{n+1} := 0 (and r_{2b} does not exist). Say "for 2j ≤ n − 1".
- "(all M_i, N_i > 0)" holds for 1 ≤ i ≤ n only (M_{n+1} = 0, N_0 = 0).
- The formula μ_{2j−1} = M_{2j−1}(1 − r_{2j−1}/r_{2j}) is for j ≤ b − 1; μ_n is treated separately, correctly.
- "Every μ_k G_k ≤ 0": in fact every term is strictly negative unless r_{2j} = r_{2j−1}. Harmless.
- "By reversing the cycle we may take x = y + 2" is more than is needed: the hypotheses and the conclusion are symmetric in x and y, so if x = y − 2 just exchange the two names. (Reversal is also legitimate: k ↦ −k maps the order (i, i+1, j, j+1) to an even permutation of a facet order.)
- The case distinction on the signs of (α_X, β_Y) is unnecessary. (S5) gives, uniformly, sign h(φ_d − φ_A) = −sign α_d and sign h(ψ_c − ψ_B) = +sign β_c. The remark "(+,+) never" in RECORD section 5 is a statement about the authors' local seven-point model (first and last edge both crossing); in my chains, where the last edge is not imposed, (+,+) occurs (for example 626 of 4,000 at V = 6). The proof does not use it.

### 2.2 D2, CLAIMS.md
- The parenthesis "(perturb so that the coordinates of C_x in every fan basis are non-zero)" is attached to the wrong sentence. Disjointness of the supports needs no perturbation: an open simplicial cone never contains both d and −d. The perturbation is needed one line later, to pass from "contains d ≈ ∓C_x" to "contains ∓C_x". It is legitimate (S is locally constant on maps). Two of the three coordinates are not facet determinants, so the perturbation cannot be dropped.
- Say that the same generic ε is used with opposite signs: d = −C_x + ε for C and −d for C^{(x)}.

### 2.3 A supplied check that tests nothing
`chk1.py`, distance 2: the line "sides of x+1, x+2, y−2" is evaluated with x = 0, y = 2, that is x = y − 2. Then x + 1 is the common neighbour M (on Π_y), x + 2 is y itself, and y − 2 is x. The printed values (−1, 0, −1), (0, 0, 1), (1, 0, 1), … are round-off noise for M, exactly 0 for y, and the unconstrained side of X. So "slot facts confirmed on one-sided examples (13 of 13)" is true for the slot '·' and the clean patterns, but the sides of the Q_i were not tested by the authors. I tested them: 553 one-sided examples (V = 6 to 12), no failure (section 5.1).

## 3. D1 line by line

**Section 1 (zigzag).** Slots of y are (X, A), edge 1, …, edge 2b − 1; slots of x are edge 2, …, edge 2b, (B, Y). W_y depends on B, Y, M only and W_x on M, X, A only, so replacing X by X\* (resp. Y by Y\*) changes one slot. If slot (X, A) were '+' in one pattern, the other pattern would have k = 0, hence '+' at slot 2, and so would the first: two neighbouring '+'. So slot (X, A) is '·' in both and k = 0. Mirror argument at x gives k = b. This is correct for b = 1 as well. Sides: odd Q_i (i ≤ 2b − 1) have n_y < 0, even Q_i have n_y > 0; even Q_i have n_x < 0, odd Q_i (i ≥ 3) have n_x > 0. Agrees with the text.

**(S1).** With M = 0: n_x = A × X and n_x·(B − X) = det(A, X, B) = h β_B (e_A α_X − a e_X) = h β_B a α_X (φ_A − φ_X). n_y = Y × B and n_y·(A − Y) = det(Y, B, A) = h a (β_Y e_B − e_Y β_B) = h a β_Y β_B (ψ_B − ψ_Y). Both expansions and both inequalities are as printed.

**(S2), (S3).** Correct. r_i > 0 because Q_{i+1} lies in one of the two open quadrants for 1 ≤ i ≤ 2b − 1.

**(S4).** In the (α, β)-plane a segment missing the origin turns by less than π. From quadrant I to III through IV it turns clockwise by δ < π, so the angle modulo π increases by π − δ: slope up (type a). Through II: slope down (type b′). From III to I through II is clockwise again: slope up (type b); through IV: down (type a′). Edge 1 starts on β = 0 with α > 0 and has β < 0 afterwards: type a. Edge 2b ends on α = 0 with β > 0 and has α < 0 before: type b. All as printed.

**(S5).** d = (1 + s + t)X − tA gives φ_d − φ_A = (1 + s + t) α_X (φ_X − φ_A)/α_d. With (S1), h(φ_d − φ_A) has the sign of −α_d: positive for type b, negative for type a′. Likewise c = (1 + s + t)Y − sB gives ψ_c − ψ_B = (1 + s + t) β_Y (ψ_Y − ψ_B)/β_c, and h(ψ_c − ψ_B) has the sign of β_c: negative for type a, positive for type b′. As printed, in every sign case.

**Chain lemma.** The coefficient of r_i T_i in Σ μ_k G_k telescopes to M_i (using M_{2j+1} = M_{2j}), the coefficient of T_i in Σ ν_k S_k telescopes to N_i (using N_{2j} = N_{2j−1}), and N_i = r_i M_i. The identity holds. Signs of μ, ν and the two strict terms are as stated. Equal slopes r_{2j} = r_{2j−1} only make one term zero.

**V = 6 by hand** (b = 1, n = 1). Vertices Y, M, X, A, Q_2, B. Edge 1 = (A, Q_2) crosses W_y, edge 2 = (Q_2, B) crosses W_x, Q_2 = (e; α, β) with α, β < 0. Edge 1 has φ_1 = φ_A and is of type a, so h(ψ_1 − ψ_B) < 0. Edge 2 has ψ_2 = ψ_B and is of type b, so h(φ_2 − φ_A) > 0. Both lines pass through Q_2: e/α = φ_A + r_1 ψ_1 = φ_2 + r_1 ψ_B, so h(φ_2 − φ_A) = r_1 h(ψ_1 − ψ_B) < 0. Contradiction.

**V = 8 by hand** (b = 2, n = 3). Multipliers: M = (1, r_1/r_2, r_1/r_2, 0), N = (0; r_1, r_1, r_1 r_3/r_2), μ_1 = 1 − r_1/r_2, μ_3 = r_1/r_2, ν_1 = r_1, ν_3 = r_1(r_3/r_2 − 1). Expanding, μ_1 G_1 + μ_3 G_3 − ν_1 S_1 − ν_3 S_3 = 0 identically. Signs: S_1 > 0; G_3 < 0; μ_1 G_1 ≤ 0 in both types of edge 2; ν_3 S_3 ≥ 0 in both types of edge 3. The sum is at most −r_1 S_1 + (r_1/r_2) G_3 < 0. Contradiction.

**Reductions and genericity.** The mirror image (reflect R³) flips every n_v, hence every wedge count; (−b, −b, 0) becomes the case treated. See section 6 for each use of "generic".

### A shorter proof of the chain lemma (the authors missed this)

In the notation of RECORD section 3 put **D_i := G_{i−1} + r_i S_i = G_i + r_i S_{i+1}** for i = 1, …, n (G_0 = S_{n+1} = 0). Then:

1. D_1 = r_1 S_1 > 0 (edge 1 is of type a).
2. If i + 1 is odd: D_{i+1} − D_i = (r_{i+1} − r_i) S_{i+1} ≥ 0, because type a means slope up and S_{i+1} > 0, type b′ means slope down and S_{i+1} < 0.
3. If i + 1 is even: D_{i+1}/r_{i+1} − D_i/r_i = (1/r_{i+1} − 1/r_i) G_i ≥ 0, because type b means slope up and G_i < 0, type a′ means slope down and G_i > 0.
4. So D_n > 0. But D_n = G_n, and edge 2b of type b requires G_n < 0. ∎

No multipliers, and each inequality is used once. Geometrically, −h·D_i is the value at Q_{i+1} of u(Q) := (e_Q − α_Q φ_A − β_Q ψ_B)/α_Q, whose numerator is the linear form vanishing on the plane (M, A, B). Seen from M in the chart (ξ, ρ) = (h·u, β/α), A is the origin, B is the vertical point at infinity, the path stays in ρ > 0, odd edges decrease ξ and even edges decrease ξ/ρ. Edge 1 puts the path in ξ < 0, it can never leave, and the last edge needs ξ > 0. In 3-space: the vertices Q_2, …, Q_{2b} alternate sides of the plane (M, A, B) in a fixed pattern that the first and the last edge contradict.

Checked on 17,500 constructed chains (V = 6 to 14): h·u < 0 at every vertex in every chain.

## 4. D2 line by line

- No fan facet {y−1, y, j, j+1}, j = y+2, …, y−3, contains x = y + 1. Correct; likewise no mirrored fan facet {x, x+1, j, j+1} contains y.
- Fan sum at direction ≈ −C_x equals w_y(C); at ≈ +C_x it equals w_y(C^{(x)}) = w_y − w_xy (A1 holds for adjacent pairs). Mirrored at x: apex x + 1, direction ≈ −C_y gives w_x(C), direction ≈ +C_y gives w_x(C^{(y)}). All four correct (1,050 random maps, no mismatch).
- Disjoint supports: correct, without genericity.
- Odd V: both patterns are the rigid one. Contradiction. Covers V = 5 (one slot) and V = 7.
- Even V: two extremal patterns k < k′ share the even slots ≥ 2k′ + 2 unless k′ = b, and then the odd slots ≤ 2k − 1 unless k = 0. So every slot is covered once. Correct.
- Reduction: λ p_{y−1} + μ p_j + ν p_{j+1} = 0 with λ, μ, ν > 0. p_j, p_{j+1} are independent because {y, y+1, j, j+1} is a facet, so both lie strictly off the line R·p_{y−1}, on opposite sides. 2b + 1 points, 2b changes: p_{y+2} and p_{y−2} on the same side, so −p_{y−1} ∉ cone(p_{y+2}, p_{y−2}).
- At x the last slot j = x − 3 = y − 2 gives −p_{y+2} = μ p_{y−2} + ν p_{y−1}, hence −p_{y−1} = (1/ν) p_{y+2} + (μ/ν) p_{y−2}. Contradiction. V = 6: the three points are p_{y+2}, p_{y+3}, p_{y+4} = p_{y−2}, and the last slot of x is (y−2, y−1). Fine.

**Observation, not a claim of the authors.** At odd V ≥ 7 my search never exceeded 2b − 2 at distance 1 (section 5.3). The triples (b, b−1, 0) and (b−1, b, 0) are excluded by the odd-V argument of D2 itself, so S = 2b − 1 would need (b, b, 1) or (b−1, b−1, −1). Both occur at V = 5 and neither was found at V = 7, 9, 11, 13. D2 may be improvable to 2b − 2 there. I have no proof.

## 5. Numerical work (my code)

### 5.1 Steps of D1 on configurations satisfying each step's hypotheses

| Step | Test | Result |
|---|---|---|
| Section 1 at y | 260 point configurations with ω_y(Z) = ω_y(Z^{X\*}) = b, V = 6…12 | slot (X, A) '·', pattern k = 0, sides of Q_i: 0 failures, in ω-language and as 4-space fan patterns |
| Section 1 at x | 293 with ω_x(Z) = ω_x(Z^{Y\*}) = b | pattern k = b, sides: 0 failures |
| Section 1, both | 1,962 maps in R⁴ with (b, b, 0) at distance 2, no half-space (V = 6…14) | k = 0 at y and k = b at x in all four patterns of every map |
| (S1)–(S5), section 3 identities | 17,500 chains (4,000 each for V = 6…12, 1,500 for V = 14) in which edges 1…2b−1 satisfy all conditions and only the last crossing is left open | 0 sign failures. Two chains failed floating-point equality tests; redone in exact arithmetic, 0 failures (coordinates up to 5.6·10⁷) |
| Last edge | same chains | crosses W_x in **0** of 17,500; G_n > 0 in all, as the lemma predicts |
| Opposite-sign control | 16,000 chains with the signs at x reversed | last edge crosses in 2,167 |
| Multiplier identity | 3,000 exact random (r, T), b ≤ 7, about 500 of them with a pair of equal slopes | 0 failures |
| Chain lemma as an LP | 4,000 random slope vectors, b ≤ 12 (V up to 28) | infeasible in all 4,000; feasible in 10,300 of 10,300 after dropping any one inequality |

The last row shows the lemma uses all 2b inequalities; no sub-chain argument can work.

### 5.2 Search for a counterexample to D1

Annealing with restarts; pair (0, 2); both signs searched separately, nothing normalised by sign(deg). Every control hit was re-verified in exact rational arithmetic with fresh test vectors.

**Attack (half-space pair and |deg| = 2b): 0 hits everywhere.**

| V | 2b | R⁴ with free functional, restarts (+2b / −2b) | best half-space margin while S = ±2b | points in R³, restarts (+ / −) | restarts reaching 2b − 1 in R³ |
|---|---|---|---|---|---|
| 6 | 2 | 1,598 / 1,593 | −0.0007 / −0.0006 | 395 / 296 | all |
| 8 | 4 | 902 / 910 | −0.0040 / −0.0036 | 213 / 160 | all |
| 10 | 6 | 230 / 229 | −0.0064 / −0.0049 | 131 / 97 | all |
| 12 | 8 | 140 / 149 | −0.0075 / −0.0055 | 91 / 66 | 87 / 62 |
| 14 | 10 | 111 / 112 | −0.0089 / −0.0144 | 63 / 48 | 33 / 25 |

In the R⁴ runs S = ±2b itself was reached in nearly every restart up to V = 12 and in about half at V = 14; the margin then climbs towards 0 and never becomes positive. This agrees with the authors' and the first referee's walks.

**Positive controls.**

| V | S = 2b, no half-space (R⁴) | half-space and S = 2b − 1 (R⁴) | deg = 2b − 1 (points in R³) |
|---|---|---|---|
| 6 | 123,668 / 123,668 | 20,793 / 20,793 | 103,818 / 103,818 |
| 8 | 9,053 / 9,053 | 226 / 229 | 628 / 628 |
| 10 | 874 / 874 | 26 / 82 | 154 / 154 |
| 12 | 140 / 145 | 0 / 53 | 45 / 47 |
| 14 | 22 / 51 | 1 / 39 | 11 / 20 |

The R⁴ half-space control fails at V = 12 and nearly fails at V = 14, so the R⁴ attack carries little weight there; the R³ attack is the meaningful one for V ≥ 12. A plain R³ search with Gaussian points (also in the logs) is weak for V ≥ 8 and I give it no weight.

**Disclosure.** My first heavy-tailed R³ search had no bound on the size of the points. It drifted to coordinates around 10¹⁰⁰ and reported "hits", including an impossible deg = 5 at V = 8. Exact recheck of 1,049 of them: largest true |deg| is 2b − 1 in every case. They are overflow artefacts, kept in `out/artefacts/`. The table above is from the corrected search (points confined to radius 10³, each hit confirmed with three fresh test vectors).

### 5.3 D2

- Intermediate statements on 1,300 maps with w_y(C) = w_y(C^{(x)}) = b and 1,311 with w_x(C) = w_x(C^{(y)}) = b (even V = 6…12, general maps in R⁴): patterns are {k = 0, k = b}; −p_{y−1} lies in every slot cone; sides alternate; p_{y+2}, p_{y−2} on the same side; at x the last slot gives −p_{x+1} ∈ cone(p_{y−2}, p_{y−1}). No failure. −p_{y−1} ∈ cone(p_{y+2}, p_{y−2}) held in 0 of the first family and all of the second, which is exactly the contradiction.
- Odd V, one-sided: w_y(C) + w_y(C^{(x)}) = 2b never reached at V = 5, 7, 9, 11, 13 (best 2b − 1), as the disjoint-support argument predicts.
- Search for S = ±2b at distance 1, general maps: **0 hits**.

| V | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
|---|---|---|---|---|---|---|---|---|---|---|
| restarts (+ / −) | 1490 / 999 | 1038 / 685 | 766 / 518 | 591 / 394 | 462 / 309 | 148 / 100 | 122 / 82 | 103 / 66 | 85 / 58 | 71 / 47 |
| best S found | 1 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
| 2b − 1 | 1 | 1 | 3 | 3 | 5 | 5 | 7 | 7 | 9 | 9 |

Control (S = 2b − 1): reached in every restart at V = 5, 6, 8, 10, in 79 of 80 at V = 12, 15 of 27 at V = 14, and never at V = 7, 9, 11, 13.

### 5.4 The authors' scripts

- `chainlemma.py`, `dist2.py`, `dist2cases.py`, `dist2d.py`, `dist2c.py`: logs reproduce **byte for byte**.
- `chk1.py`: only `aff2_8_2_one_4.json` is supplied, so only the ten distance-2 lines can be rerun; they are identical. The other lines of `chk1.txt` need data that is not in the package.
- `aff2.py` (time-budgeted, 60 s): mode two, V = 8 and 10, distance 2: target never reached (0 of 491, 0 of 361). Mode one, V = 8: 36 of 927. Same outcome as the log.
- `walk2.py`: the command-line arguments are not recorded. With seeds 1 and 2, 300 steps, 30 seeds each: every final margin negative (best −0.003), small facet determinants at the end. Same qualitative outcome; I cannot compare line by line.
- `chainlemma.py` does test (S1), (S3), (S4), (S5) as described. `dist2cases.py` imports `dist2.py`, which has no main guard and reruns 16 million samples on import.

## 6. Edge cases and every use of "generic"

| Where | Legitimate? |
|---|---|
| ℓ < 0 strictly on the other vectors | Yes. Moving a vector with ℓ = 0 keeps facet determinants non-zero, deg, and the half-space property. |
| Π_x ≠ Π_y, a ≠ 0, β_B ≠ 0 | Automatic: A is strictly on one side of Π_y, B of Π_x (they are endpoints of crossing edges). |
| α_X ≠ 0, β_Y ≠ 0 | Automatic: these are the block facets {y−1, y, y+1, y+2} and {y, y+1, y+2, y+3}. Not said in the text. |
| edge lines miss λ\* (types defined, feet have finite sky coordinates) | By perturbing points; deg is locally constant. Should be said once. |
| equal slopes r_{2j} = r_{2j−1} | Same event as the previous line. Harmless in either proof of the chain lemma. |
| D2, coordinates of C_x in fan bases | Needed and legitimate (2.2). |
| D2, independence of p_j, p_{j+1} and p_{y−1} ≠ 0 | Automatic from facets {y, y+1, j, j+1} and {y−1, y, y+1, y+2}. |

V = 5 and 7: only D2 applies; fine. V = 6: D1 with n = 1 and D2 with three points; both checked by hand above. V = 8: by hand above. "x = y + 2 by reversal" and "all four counts +b by mirror image": both correct (2.1, section 3).

## 7. Stated more strongly than proved?

- D1 and D2 are stated exactly as strongly as their proofs support. D2 gives S ≤ 2b − 1; the lower bound follows by mirror image and is not written.
- RECORD status line, "every ingredient checked numerically": not the sides of the Q_i (2.3), and, as the authors say, not the zigzag on a real example.
- RECORD section 4, "(H) at h = 2 for every V": I can confirm the table entries that are D1 and D2. (H) itself is not defined in the package.
- Is D1 true for a trivial reason? No single-vertex or single-edge reason exists: half-space pairs at distance 2 with triples (b, b, 1), (b, b−1, 0), (b−1, b, 0) all occur (V = 6…14, exact). The LP test shows all 2b inequalities are needed. The short proof in section 3 is as trivial as it gets.
- False for V ≥ 14? The proof is uniform in b, the LP form of the lemma was tested to V = 28, and chains to V = 14. Search evidence beyond V = 14 does not exist.

## 8. What I could not check

- Lemma W, A1, A2, C1, C2, Proposition A and Theorems 1–3 were assumed as instructed. I tested W, A1, A2 and Proposition A numerically (no failure) but did not re-read their proofs.
- (H), the SAT results and the earlier records are not in the package.
- The proofs were checked by reading and by numerical tests of each step, not formalised.
- Search evidence is thin at V = 14 (controls reached in about half the restarts) and absent above. The R⁴ half-space search has no power for V ≥ 12.
- Step tests are floating point; exact arithmetic was used for all control hits, for the artefact recheck, for the multiplier identity and for the two chains with failed equality tests.
- `chk1.txt` beyond distance 2 and `walk2.txt` line by line could not be reproduced (missing data, unrecorded arguments).
- The conjecture S ≤ 2b − 2 for adjacent pairs at odd V ≥ 7 is an observation from search only.
