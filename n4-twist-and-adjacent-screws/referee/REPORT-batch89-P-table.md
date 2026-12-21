# Batch 89 follow-up: full invariant tables for P (V = 12) and P14 (V = 14), and the screw family behind P

All values come from my own exact code (rev/core89.py, rev/ptable.py, rev/ptable2.py, rev/screw*.py), using the conventions of
REPORT-batch89.md. Γ* negates the odd labels. H = Γ_ev, Q = Γ_od.

How each quantity is computed:
- **a** is the a of Prop. 45.1 at its best perturbation. At each vertex p_j the signs of D_{j−1}, D_j, D_{j+1} can be chosen
  independently, because these are three independent linear functionals. So a_opt = ½Σ_j min over the 3 free signs of
  #(sign changes around P_j). Any perturbation is admissible in the chain, so a_opt is the right value.
  a_ub = ½ΣA_j + 2V is given for comparison.
- **m∥** follows (S1) and **m×** follows (S2). Both identities x₂ = σ + m∥ and x₂ = 2·lk(H, −Q) + m× were checked exactly for all
  polygons below.
- **λ_j** = I(A K_j, Δ_j − Δ′_j), where Δ′_j = cone(p_{j−1}, −p_j, p_{j+1}). Σλ_j = x₂ − x₂* was checked.

## 1. P (V = 12) and P*

| | x | x₂ | a_opt (a_ub) | b | x(H) | x(Q) | σ | lk(H,−Q) | m∥ | m× | ½Σβ | ½Σμ | Σ⌈β/2⌉ |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| P | 12 | −12 | 36 (54) | 18 | 2 | 2 | 4 | −1 | −16 | −10 | 18 | 18 | 24 |
| P* | 6 | 12 | 24 (42) | 30 | 2 | 2 | 4 | 0 | 8 | 12 | 18 | 18 | 24 |

Per sphere, **every j is the same**:
- P: A_j = 5, B_j = 3, μ_j = 3, β_j = 3, λ_j = −2, and the per-sphere a-count is 6.
- P*: A_j = 3, B_j = 5, β_j = 3, λ_j = +2, and the per-sphere a-count is 4.
- λ = m∥(P) − m∥(P*) = −16 − 8 = −24 = −Σ⌈β_j/2⌉. This is the extreme of the lune bound, with every sphere at its maximum.

**Slack in the chain for Γ = P.** The chain is
2x ≤ a + x₂ ≤ a + x₂* + Σ⌈β/2⌉ ≤ a + x₂* + ½Σβ + V/2 ≤ (½Σμ) ≤ (b) ≤ V²/2 + V/2 + x₂*.

| step | slack |
|---|---|
| 2x ≤ a_opt + x₂ (24 ≤ 24) | **0** |
| x₂ ≤ x₂* + Σ⌈β/2⌉ (−12 ≤ 36) | **48**, since λ sits at the opposite extreme |
| Σ⌈β/2⌉ ≤ ½Σβ + V/2 (24 ≤ 24) | **0**, since every β_j is odd |
| ½Σβ ≤ ½Σμ (18 ≤ 18) | **0** |
| ½Σμ ≤ b (18 ≤ 18) | **0** |
| a_opt + b ≤ V²/2 (54 ≤ 72) | 18 |
| total: V²/2 + V/2 + x₂* − 2x = 66 | 0 + 48 + 0 + 0 + 0 + 18 |

**Slack in the exchanged chain, for P*.** The total is V²/2 + V/2 + x₂(P) − 2x(P*) = 54.

| step | slack |
|---|---|
| 2x* ≤ a* + x₂(P*) | 24 |
| x₂(P*) ≤ x₂(P) + Σ⌈β/2⌉ (12 ≤ 12) | **0** |
| Σ⌈β/2⌉ ≤ ½Σβ + V/2 | 0 |
| ½Σβ ≤ ½Σμ | 0 |
| ½Σμ ≤ b(P*) | 12 |
| a* + b* ≤ V²/2 | 18 |

So the sharp theorem is tight on P in the direction P* → P, and Prop. 45.1 is tight on P itself. Neither chain is tight overall.

## 2. P14 (V = 14; rev/runs/x_alpha2_14.txt, twisted) and P14*

| | x | x₂ | a_opt (a_ub) | b | x(H) | x(Q) | σ | lk(H,−Q) | m∥ | m× | ½Σβ | ½Σμ | Σ⌈β/2⌉ |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| P14 | 16 | −11 | 51 (72) | 26 | −4 | −4 | −8 | −3 | −3 | −5 | 21 | 26 | 28 |
| P14* | 8 | 16 | 33 (54) | 44 | −4 | −4 | −8 | −1 | 24 | 18 | 21 | 26 | 28 |

Per sphere, for j = 1..14:
- P14: A_j = 5 7 7 7 7 7 5 7 7 7 5 7 5 5, so B_j = 10 − A_j. μ_j = 5 at the five spheres with A_j = 5 and 3 elsewhere.
- β_j = 3 for all j.
- λ_j = −2 for all j except j = 10, where it is −1.
- The a-count is A_j + 1, i.e. 6 or 8.
- In P14* A and B are exchanged.
- λ = −27.

Chain slack for P14, total 89:
- 2x ≤ a + x₂: 8;
- x₂ ≤ x₂* + Σ⌈β/2⌉: 55;
- Σ⌈β/2⌉ ≤ ½Σβ + V/2: 0;
- ½Σβ ≤ ½Σμ: 5;
- ½Σμ ≤ b: 0;
- a + b ≤ V²/2: 21.

## 3. Structure: P is the k = 3 member of the screw family screw(4k; k, k+1)

I scanned every screw(V; a, b) at V = 8..30 (rev/screwscan*.py; exact code, all minors checked).

**P matches a screw.** screw(12; 3, 4) has (x, x₂, x*, x₂*) = (12, −12, 6, 12). It also has the same A_j ≡ 5, B_j ≡ 3, β_j ≡ 3,
λ_j ≡ −2, a_opt = 36 and b = 18 as P (rev/ptable2.log). Its twist is, up to an orientation-preserving map, screw(12; 3, 2).
- The only difference is the split of σ. P has x(H) = x(Q) = 2. The noisy screw has σ = 0, because its halves are nearly degenerate.
  Hence m∥ and m× differ too.
- P is not metrically close to the screw. Its edge angles are 85°–127°, against a uniform 104.5° for the screw. I cannot certify
  an isotopy; what I can say is that P has all the screw's combinatorial invariants.
- P is not a cable. Nearest-vertex angles are ≥ 42°, and neither half lies near a great circle.

**P14 is not a screw.** No screw(14; a, b) has its invariants. The best screw at V = 14 for α = 2 is screw(14; 5, 11), with
(x, x₂*) = (14, 16), which P14 beats.

### The family Γ_k = screw(4k; k, k+1)

Exact values for k = 3..10 (V = 12..40), freshly built with noise:

| | value |
|---|---|
| x | k(k+1) |
| x₂(Γ*) | 2k(k−1) |
| A_j | 2k−1 |
| B_j, β_j | 2k−3 |
| λ_j | −(k−1) |
| a_opt | 4k² = V²/4 |

- Prop. 45.1 is exactly tight on every member: 2k(k+1) = 4k² − 2k(k−1).
- This pattern is verified exactly for each k ≤ 10. It is **not proved** for general k.

### Consequence: (J_α) is false for every α > 3/2 (numerical for each verified V)

- x + α·x₂* − V²/4 = (2α − 3)k² − (2α − 1)k. This is positive iff k > (2α − 1)/(2α − 3).
- At α = 2 it is positive for k ≥ 4. The first member is **screw(16; 4, 5)**: x = 20, x₂* = 24, so x + 2x₂* = 68 > 64 = V²/4.
  - It was re-verified in the independent Python code with fresh noise (M = 10⁶) and all 1820 minors nonzero (rev/verify_screwJ.log).
  - Coordinates are in that log.
  - Also screw(20; 5, 6): 110 > 100, and screw(24; 6, 7): 162 > 144.
- By the exact cable invariance of (x + αx₂*)/V² (REPORT-batch89 H8), each of these refutes (J₂), and every (J_α) with
  α > α_c(V), in the asymptotic form.
- Smallest critical α found among all screws: 1.833 at V = 16, 1.700 at V = 24, 1.643 at V = 32, and 1.611 at k = 10 (V = 40).
- So **(J_α) is refuted rigorously for α > 1.6111** (finite verified polygons plus cabling). It is refuted for all α > 3/2 if the
  pattern holds for all k.
- At α = 3/2 the family gives exactly V²/4 − V/2, which is not a violation. As k → ∞ the family's ratio tends to (1 + 2α)/16,
  which equals ¼ at α = 3/2.

**Answer to (5).** x + 2x₂(P*) = V²/4 on P is not a sharp inequality. It is the crossover point k = 3 of the family above, where
5k² − 3k = 4k². The proposed line x + 2x₂* = V²/4 through P and the screw corner is crossed by the same family from k = 4 on.

The extreme points now known in the (x, x₂*)/V² plane:
- the screws (V/2 − 1, V/2 − 2), tending to (¼, 0);
- the family Γ_k, tending to (1/16, 1/8).

The line through these two is x + (3/2)·x₂* = V²/4. **(J_{3/2}) is the new sharp candidate (GUESS)**. It is tight asymptotically
at both ends, so it is fragile. The middle ground, e.g. screw(V; r, r+1) with r < V/4, lies inside (rev/screw_alpha.log). α = 1
keeps plenty of room on all of these.

## Do not build on

- (J₂), and (J_α) for any α > 1.6111: refuted by screw(16; 4, 5), screw(20; 5, 6), … (all exact) together with cable invariance.
- "P is a new non-screw extremal": P has the invariants of screw(12; 3, 4).
- The general-k formulas for screw(4k; k, k+1): numerical for k ≤ 10 only.
- The σ split of these screws: it depends on the noise, because their halves are nearly degenerate.

## Files

rev/ptable.py (+ .log, .json), ptable2.py (+ .log), screwscan.py (+ .log), screwscan_fast.py (+ .log), screw_alpha.py (+ .log),
verify_screwJ.py (+ .log).


## Γ_10 confirmation

Code: rev/gamma10.py (exact integers, core89). Logs: rev/gamma10_family.log and rev/gamma10_cable.log. Coordinates:
rev/gamma10_seed11.json.

**Generating rule.**
- p_j = round(M·(cos 2πkj/V, sin 2πkj/V, cos 2π(k+1)j/V, sin 2π(k+1)j/V)) + n_j for j = 1..V, with V = 4k.
- n_j is 4 independent uniform integers in [−eps, eps], drawn from Python random.Random(seed) in the order j = 1..V, coordinates 1..4.
- The witness uses M = 10⁶, eps = 40, seed = 11.
- Rounding of cos/sin is IEEE-dependent, so the authoritative object is the stored integer list, reproduced below.

**(1) Invariants.** x(Γ_10) = 110 and x₂(Γ_10*) = 180, in exact integer arithmetic.
- Each was computed with two different cone points, with identical results. No degeneracy was raised.
- Here Γ* negates the odd labels and x₂ = lk(·, −H) + lk(·, −Q).

**(2) Genericity checked.**
- All C(40, 4) = 91 390 4×4 minors of vertex quadruples are nonzero. This is the hypothesis of a45 §1.
- Hence all minors of Γ* are nonzero too, since they equal ± those of Γ. Hence edges are short arcs, and Γ ∩ −Γ = ∅ (batch-88 G1
  argument).
- In addition, the lk routine raises an error on any non-transversal intersection of an arc with a cone triangle, other than the
  two structural cases that are disjoint by construction. None was raised.
- **Caution:** the unperturbed rounded screw is degenerate. It has 10 050 zero minors at k = 10 (69 at k = 3), because the vertices
  j, j+4, j+8, … share their first two coordinates. So the values above belong to the perturbed polygons, not to the exact screw.
- For the refutation this does not matter: one generic polygon is a valid witness.

**(3) Perturbation stability.** For each k = 3..10 I used five independent perturbations:
- three with M = 10⁶, eps = 40 (seeds 11, 22, 33);
- one with M = 10⁹, eps = 10⁴ (seed 44);
- one with M = 10⁶, eps = 2000 (seed 55).

All five are generic (0 zero minors) and give identical values in every case:

| k | V | x | x₂(Γ*) | k(k+1), 2k(k−1) |
|---|---|---|---|---|
| 3 | 12 | 12 | 12 | 12, 12 |
| 4 | 16 | 20 | 24 | 20, 24 |
| 5 | 20 | 30 | 40 | 30, 40 |
| 6 | 24 | 42 | 60 | 42, 60 |
| 7 | 28 | 56 | 84 | 56, 84 |
| 8 | 32 | 72 | 112 | 72, 112 |
| 9 | 36 | 90 | 144 | 90, 144 |
| 10 | 40 | 110 | 180 | 110, 180 |

Stability over five random perturbations is evidence, not proof, that every small generic perturbation gives these values. The
witness does not need it.

**(4) Cable.**
- The m = 2 cable is C = (10⁴·p_j + u_(s,j)) for strand s = 1, 2 and j = 1..40. The u are uniform integers in [−10⁸, 10⁸], i.e.
  1% relative, from random.Random(77).
- C is generic: all 1 581 580 minors are nonzero.
- x(C) = 440 = 4·110 and x₂(C*) = 720 = 4·180, both exact. So (x + αx₂*)/V² is the same at V = 80 as at V = 40.
- The cabling claim does not depend on this check. It rests on the scaling law (REPORT-batch89 H8), whose hypotheses are:
  - V even, so the twist commutes with cabling;
  - the strands lie in thin disjoint tubular neighbourhoods of Γ, of −Γ and of the skip polygons, so all linking numbers scale by
    m² by homology;
  - the cable is generic.
- I verified the scaling numerically for m = 2, 3 on seven polygons, and here.

**Threshold.** x + αx₂* > V²/4 = 4k² ⇔ k(k+1) + 2αk(k−1) > 4k² ⇔ 2α(k−1) > 3k − 1 ⇔ **α > (3k − 1)/(2(k − 1))**.
- At k = 10: 110 + 180α > 400 ⇔ α > 290/180 = **29/18** (≈ 1.6111).
- Since x, x₂* > 0, the absolute value |x + αx₂*| equals x + αx₂*, so the same threshold holds for the two-sided form.
- With cabling, Γ_10 refutes (J_α) in the asymptotic form for every α > 29/18. (3k − 1)/(2(k − 1)) decreases to 3/2 as k grows, so
  the bound 3/2 needs the pattern for all k.

Γ_10 coordinates (M = 10⁶, eps = 40, seed 11):
```
 1  (17, 1000031, -156415, 987705)
 2  (-999975, 35, -951073, -309034)
 3  (25, -999980, 454030, -890969)
 4  (999983, -28, 809034, 587783)
 5  (-22, 999971, -707079, 707072)
 6  (-999964, 10, -587768, -808979)
 7  (-20, -999961, 890968, -453963)
 8  (999968, -33, 308981, 951041)
 9  (-10, 1000036, -987725, 156453)
10  (-999999, 16, 35, -1000015)
11  (26, -1000011, 987685, 156457)
12  (999960, -30, -308999, 951052)
13  (12, 1000030, -891037, -453998)
14  (-1000000, -11, 587810, -809021)
15  (-37, -1000032, 707139, 707080)
16  (1000011, -27, -809020, 587794)
17  (-32, 999962, -454030, -891020)
18  (-1000014, -34, 951077, -309009)
19  (10, -999987, 156403, 987720)
20  (1000040, -15, -1000006, 3)
21  (-29, 999999, 156436, -987727)
22  (-999988, -25, 951034, 309008)
23  (-28, -1000039, -454023, 891026)
24  (1000022, -18, -808986, -587801)
25  (17, 1000025, 707091, -707131)
26  (-999987, 9, 587759, 809027)
27  (13, -1000013, -891047, 453984)
28  (1000035, -2, -309055, -951071)
29  (-17, 1000010, 987725, -156401)
30  (-1000028, -35, -22, 999987)
31  (16, -1000007, -987727, -156396)
32  (1000002, -3, 309026, -951088)
33  (-31, 999971, 890993, 454024)
34  (-1000009, -39, -587749, 809024)
35  (7, -999961, -707089, -707131)
36  (1000035, 21, 809050, -587808)
37  (9, 999983, 454030, 890986)
38  (-1000001, -11, -951019, 309008)
39  (-16, -1000020, -156394, -987658)
40  (999985, 9, 1000021, 37)
```

## Record screws: degeneracy

R_V = screw(V; V/2−1, V/2−2), V even, and M_V = (cos φ_j, sin φ_j, cos 2φ_j, sin 2φ_j) with φ_j = 2πj/V.

Code:
- rev/exactscrew.py: exact cyclotomic zero sets, saved to rev/exact_zero_quads.json;
- rev/screw_exact_conditions.py: the conditions on the exact polygon;
- rev/screw_sides.log;
- rev/screw_perturb.py: perturbations.

Logs are next to each script.

### (1) Exact genericity: R_V is never generic, for any even V

**Reduction (proved).**
- Write a point of R⁴ = C² as (u, v). A real 4×4 minor equals a nonzero constant times det[u_i, ū_i, v_i, v̄_i]. This is a fixed
  change of basis.
- For M_V, with z_i = ω^{j_i} and ω = e^{2πi/V}, the minor is det[z, z⁻¹, z², z⁻²]. Multiplying row i by z_i² gives
  ±det[z³, z, z⁴, 1]. That is the generalised Vandermonde with exponents {0, 1, 3, 4}, equal to ±Vandermonde(z)·s_(1,1)(z) =
  ±Vandermonde·e₂(z).
- So for distinct vertices: **minor = 0 ⇔ e₂(z₁..z₄) = 0.** The authors' criterion is correct.

**R_V and M_V have the same zero minors.**
- z^{V/2} = (−1)^j, so the R_V vertex j is (−1)^j·conj(z, z²). Hence R_V minors are ± M_V minors on the same index sets.
- Also R_V* = conj(M_V) exactly, where Γ* negates the odd labels. Complex conjugation of both factors has det +1, so it is
  orientation-preserving. So x₂(R_V*) = x₂(M_V) holds exactly.

**Side check of the coordinator's §0 remark.** Exchanging r and s is the coordinate permutation (1 2 3 4) → (3 4 1 2). That is two
transpositions, an even permutation, so it is an orientation-preserving isometry. Correct.

**Degeneracy for every even V (proved).** For the quadruple {j−1, j, j+1, j+V/2}:

e₂(zω⁻¹, z, zω, −z) = z²(ω⁻¹ + 1 − ω⁻¹ + ω − 1 − ω) = 0.

So **the vertex p_{j+V/2} lies on P_j for every j and every even V**. This includes V ≡ 2 (mod 4).

Exact zero-minor counts, from the exact test in Q(ω) (reduction of Σ ω^{a+b} modulo Φ_V, integer arithmetic):

| V | 8 | 10 | 12 | 14 | 16 | 18 | 20 | 22 | 24 | 26 | 28 | 30 | 32 | 34 | 36 | 38 | 40 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| zero minors | 10 | 20 | 51 | 42 | 52 | 144 | 85 | 110 | 270 | 156 | 175 | 510 | 232 | 272 | 657 | 342 | 370 |

In addition to the {j−1, j, j+1, j+V/2} family:
- **4 | V:** the quarter quadruples {j, j+V/4, j+V/2, j+3V/4}. These are the authors' example.
- **Other patterns** of the form {a, a+d, a+V/2, a+V/2+d}-type gap classes.
- **6 | V:** dependent *triples* {j, j+V/3, j+2V/3}, which lie on one great circle.
- The halves contain zero quadruples for most V ≡ 0 (mod 4) and for V = 18, 24, 30, 36.

### (2) Which invariants are well defined on the exact R_V

Conditions needed:

| quantity | needs |
|---|---|
| x, x₂, x(Γ*), x₂(Γ*) | short edges (consecutive vertices independent), and the arcs of the curve disjoint from the arcs of −Γ, −H, −Q (and the same for Γ*) |
| σ | H ∩ −H = ∅ and Q ∩ −Q = ∅ |
| m× | H ∩ −Q = ∅ |
| A_j, B_j, μ_j, β_j, b, a, and the per-sphere data of Lemma 45.3 and Prop. 45.1 | no vertex other than p_{j−1}, p_j, p_{j+1} on P_j |

The linking numbers need only the disjointness conditions, not genericity. On the exact R_V:

- **Disjointness holds for V = 8..40, both residues mod 4.** I checked every pair of arcs:
  - Γ/−Γ, Γ/−H, Γ/−Q, the same three for Γ*, and H/−Q, H*/−Q*;
  - H/−H and Q/−Q, except at V = 8.
  - For each pair: if the 4 endpoints are independent the arcs cannot meet. If they are dependent (exact zero set), the unique
    relation is solved and tested for a non-negative pattern.
  - Shared-endpoint pairs would need a dependent triple. The only dependent triples are {j, j+V/3, j+2V/3}, which contain no
    consecutive or gap-2 pair for V ≥ 8.
  - **Exception: V = 8.** H and −H meet in 4 arc pairs (H is a planar 4-gon), and likewise Q. So σ(R_8) is undefined. The five
    perturbations all gave σ = 0.
- So x, x₂, x(Γ*), x₂(Γ*) are well defined on the exact R_V for all V = 8..40, and σ and lk(H, −Q) for V = 10..40. Exact-polygon
  values:
  - x = (V/2−1)(V/2−2);
  - x₂ = 4 − V;
  - x(Γ*) = 2;
  - x₂(Γ*) = 4;
  - σ = 4 (V ≥ 10).
- **A_j, B_j, β_j, b, a fail the hypothesis.** p_{j+V/2} ∈ P_j, so the two edges e_{j+V/2−1}, e_{j+V/2} have an endpoint on P_j.
  This holds for every even V, both residues. a45 §1 defines these quantities only under "all minors nonzero", and that fails.
  - Mitigating fact (checked V = 8..40): the neighbours p_{j+V/2±1} lie on **opposite** sides of P_j for every j. So after any
    small perturbation, exactly one of those two edges crosses P_j. The counts A_j and B_j are perturbation-independent; which
    edge crosses is not.
  - For V ≡ 2 (mod 4), p_{j+V/2} is a vertex of the half containing f_j. So the β_j edge data at that vertex are likewise
    perturbation-dependent individually.
  - I did not certify the per-sphere λ_j on the exact polygon. Only Σλ_j = x₂ − x₂* = −V is defined there.

**Rigour.** Zero minors are exact (cyclotomic test). Signs of nonzero quantities come from exact integer arithmetic on coordinates
rounded at 10⁴⁰, with a threshold. The set of sub-threshold minors coincided exactly with the exact zero set for every V. That is a
certified-numerics argument with about 25 digits of margin, not a symbolic proof.

### (3) Perturbation stability, V = 8..40

Five independent perturbations per V:
- three with M = 10⁹, eps = 10³;
- one with M = 10¹², eps = 10³;
- one with M = 10⁶, eps = 30.

**Nothing varied for any V.** Every case gave x = (V/2−1)(V/2−2), x₂ = 4 − V, x(Γ*) = 2, x₂(Γ*) = 4, and σ = 4 (σ = 0 at V = 8).
These also did not vary: b = V/2, b(Γ*) = V(V−4)/2 − V/2, ΣA, Σβ = V, and max A_j(Γ*) = 1.

The values agree with the exact-polygon values in (2).

### (4) Recommended wording

- **Target:** "x₂(M_V) = 4 for the exact trigonometric moment polygon M_V (V even), equivalently x₂(R_V*) = 4 with R_V* = conj M_V."
  This is a statement about one explicit polygon. It is meaningful because M_V is disjoint from −M_V⁽²⁾ (verified V ≤ 40; to be
  proved in general as part of the target).
- **Transfer is automatic.** Disjointness of compact curves is an open condition, and lk is invariant under a homotopy of the
  vertices that keeps the curves disjoint. So every sufficiently small perturbation, generic or not, has the same x, x₂, x(Γ*),
  x₂(Γ*), and σ for V ≥ 10. A proof for the exact polygon therefore gives the statement for all small generic perturbations.
- **Caveat for the brief.** Do not apply a45 lemmas that assume all 4×4 minors are nonzero to the exact screw. Apply them to a
  small generic perturbation, whose linking invariants coincide with the exact ones. Per-sphere counts such as A_j and β_j are
  defined only after perturbation; their totals are perturbation-independent here, but not proved so in general.
- The alternative wording "for every sufficiently small generic perturbation" is correct but weaker. It is equivalent once
  disjointness of the exact polygon is known.
