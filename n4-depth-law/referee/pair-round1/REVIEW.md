# Referee report: the pair theorem (review-pair-2026-11-30)

Independent cold review, 2026-11-30. All numbers below come from my own code (`referee-code-2026-11-30.zip`), written from the definitions in CLAIMS.md. The authors' scripts were run only at the end.

**Bottom line.** I found no counterexample to any of C1–C8, and the proofs of C1–C4 and C6–C8 hold up line by line. I found one real error in a statement (the sign in Proposition A, C5), one mis-statement of the setting in CLAIMS.md, one small unstated genericity step in the proof of Theorem 2, and several places where the scripts do not test what the text says. None of these breaks a theorem. Separately, I believe adjacent pairs can be settled by a short argument (section 6); the even-V distance-2 case I could not settle.

## 1. Verdicts

| Claim | Verdict | Remark |
|---|---|---|
| Setting | **Mis-stated** | "the two pairs … not adjacent" is wrong: the V facets {i, i+1, i+2, i+3} must be included. |
| Lemma W, A1, A2 | OK to assume | Proof of W reads correctly; A1 and A2 hold in every exact test. |
| C1 | **CONFIRMED** | Holds for every pair, adjacent ones included. |
| C2 | **CONFIRMED** | Two wording fixes (section 3.2). |
| C3 (Theorem 1) | **CONFIRMED** | The parenthetical Edge Lemma needs one more line (section 3.3). |
| C4 (Theorem 2) | **CONFIRMED WITH CORRECTION** | An unstated general-position assumption; legitimate, but must be said (section 3.4). |
| C5 (Proposition A) | **CONFIRMED WITH CORRECTION** | Sign is wrong as written: with C_k = (P_k, −1) the link degree is **+ω_v**, not −ω_v. The sign is universal, so C7 survives. First bullet has no written proof (I supply one). |
| C6 (Lemma A) | **CONFIRMED** | Proof checked; 0 violations in 219,633 qualifying samples. |
| C7 (Theorem 3) | **CONFIRMED** | Given the C5 sign fix (mirror image). |
| C8 (Corollary) | **CONFIRMED** | Follows from C3, C4, C7 and A2. |

"Confirmed" means: I read every step and could not break it, and a search that readily finds the known positive controls found nothing. It is not a formal verification.

## 2. Errors and corrections, with numbers

### 2.1 Setting (CLAIMS.md, line 8)
Gale evenness gives V(V−3)/2 facets, including the V blocks {i, i+1, i+2, i+3}. Excluding "adjacent" pairs would leave V(V−5)/2 facets, which is not a sphere. `fr.py` does include them, and both Lemma W (triangle {V−1, 1, 2} in the link of 0) and Theorem 2 at distance exactly 3 (facet {y, y+1, y+2, y+3}) need them. I checked for V = 5…12 that the stated ordering (i, i+1, j, j+1) is a coherent orientation (it agrees with an orientation I propagated across ridges).

### 2.2 Proposition A: the sign (RECORD 4.1)
With the normalisation written in RECORD 4.1, i.e. C_k = (P_k, −1), C_x = (−X, 1), C_y = (−Y, 1), and s_G = sign det in the order (i, i+1, j, j+1):

- link degree of v for a point configuration = **+ω_v(Z)**;
- w_y(C) = **−**ω_y(Z^{X\*}), w_y(C^{(x)}) = **−**ω_y(Z), same at x;
- deg C = **−**ω_x(Z) − ω_y(Z) + w_xy(C);
- (b, b, 0) ⟺ all four wedge counts equal **−b**.

Explicit counterexample to the printed sign (exact integer arithmetic). V = 6, points
P_0 = (0,0,0), P_1 = (0,1,0), P_2 = (−1,−1,−1), P_3 = (−1,−1,1), P_4 = (2,3,5), P_5 = (1,0,0).
All nine facet determinants are non-zero (2, 7, −4, 5, −11, −10, 1, 2, 8). The edge P_2P_3 crosses W_0 at (−1,−1,0) from n_0 < 0 to n_0 > 0, so ω_0 = +1. The link degree is w_0 = **+1** for C_k = (P_k, −1), and −1 for C_k = (P_k, +1).

Second example, a half-space pair. V = 8, x = 4, y = 0, points
(0,−5,2), (2,2,−4), (5,−6,5), (0,−1,3), (−2,−3,−2), (−4,0,−3), (3,−6,−3), (−6,−6,0):
ω_y(Z) = −1 but w_y(C^{(x)}) = +1; ω_y(Z^{X\*}) = −1 but w_y(C) = +1.

Statistics (exact arithmetic, V = 6…12): among 3,780 vertices, 195 had ω_v ≠ 0; w_v = +ω_v in all 195 and −ω_v in none. On 420 half-space configurations (distances 1 to V/2) the four identities hold with the minus sign in 420/420 and fail as printed in every case where the count is non-zero (120, 17, 121, 21 cases).

Cause: `aff.py` lifts with C'_k = (P_k, **+1**), not (P_k, −1). With C_k = (P_k, 1), C_x = (−X, −1), C_y = (−Y, −1) every formula of 4.1 is correct as printed (240/240 exact). **Fix:** change the lift in the text, or flip the signs.

Why C7 survives: what the proof needs is that the sign is the same at x and at y, which is true. With the corrected sign, (b, b, 0) corresponds to "all four counts = −b", the mirror image of the case treated in 4.2–4.3; the mirror case (−b, −b, 0) corresponds to "+b". Both are excluded, and the statement is |deg| ≤ 2b − 1.

Missing proof of the first bullet. The text offers a linking-number heuristic and a numerical check. Here is a proof: for G = (v−1, v, j, j+1) and C_k = (P_k, −1), subtracting row v gives det C_G = −det(a, e_j, e_{j+1}) with a = P_{v−1} − P_v, e_k = P_k − P_v. The fan triangle covers d ≈ −(P_{v+1} − P_v) iff the edge P_jP_{j+1} meets W_v. If it does, at q = −s·a' − t·a (a' = P_{v+1} − P_v), then det(a, e_j, e_{j+1}) has the sign of det(a, e_j, q) = s·n_v·e_j. So s_G = +1 exactly when P_j is on the negative side, i.e. the crossing goes from n_v < 0 to n_v > 0. Hence w_v = +ω_v, one sign for all v.

Fact (F) is correct (200,000/200,000 samples, and the proof is immediate).

### 2.3 Theorem 2: unstated general position (RECORD §3)
"p_{x−1} ∈ −K_y … strictly inside" needs K_y to be a proper cone, i.e. det(C_x, C_y, C_{y−1}, C_{y+1}) ≠ 0, and likewise det(C_x, C_y, C_{x−1}, C_{x+1}) ≠ 0. These are **not** facet determinants at distance ≥ 3, so they can vanish for a legitimate map. The repair is one sentence: S is locally constant on the open set of maps, so perturb C until both are non-zero. The other strictness the proof needs is automatic: in −p_{y+1} = α p_{y−1} + β p_{x−1}, α ≠ 0 because {x−1, x, y, y+1} is a facet. Also say explicitly that d is a generic direction near −C_{y+1} and that the same d is used for C and C^{(x)}.

### 2.4 Scripts that do not test what the text says
- `aff.py` counts a mismatch only when |link degree| ≠ |wedge count|, and uses the lift (P, +1). It supports "one universal sign" but not the sign printed in RECORD 4.1.
- `ep.w` multiplies every link degree by sign(deg C) (+1 when deg = 0). `climbfix.py` and `climbpair.py` score S·sign(deg C). A map with S = 2b and deg < 0 would be scored −2b and never found. In my search, which does not normalise, every stored hit had deg > 0 (38 exact examples), so I saw no sign that this matters; it is still a blind spot in the kill test.
- No supplied script compares w_y(C), w_y(C^{(x)}) in 4-space with the wedge counts of Z^{X\*}, Z. `chk1.py` works entirely in ω-language. So "every intermediate claim checked numerically" (RECORD, status line) overstates. I checked these identities exactly (2.2).
- The even-distance control of `climbfix.py` at V = 10 is too weak to mean much (authors: 1 hit in 619; my 45-second rerun: 0 in 448).

## 3. Proofs, line by line

### 3.1 C1
Correct. A1 on the link of y gives w_y(C^{(x)}) = w_y − w_xy for any x ≠ y; Lemma W applies to C^{(x)}; equality forces w_x = b and w_y − w_xy = b, and symmetrically w_y = b. Nothing uses non-adjacency.
Numerics: 1,200 random maps and 44,287 states along climbs (V = 5…11, all pairs, 1.6 million pair evaluations): no S > 2b, and every S = 2b had triple (b, b, 0). S = 2b occurred only at even V and distance 2 or 4.

### 3.2 C2
Correct, including the ends (x = y ± 3: slots 1, 2 or 2b−1, 2b; k = 1 or k = b) and x = y ± 2 at odd V (the single slot is slot 1 or 2b−1, both odd).
- The counting argument should also dismiss runs of sum ≤ 0; there is no room for them. Trivial.
- "g ≡ y in every case": for k = 0 and k = b no gap vertex was defined. Set g = y + 2 and g = y − 2.
- "The same slot cannot be '+' in both" is true with no genericity and for any signs: writing d in the two cones gives coefficients β and −β′ on c_x, both required positive.
Numerics: 70,280 extremal vertices (w_y = ±b) on climbed maps and 231 on random maps: no cone triangle covers, pattern rigid at odd V, b isolated '+' at even V, in every case. In my 38 stored (b, b, 0) maps and the authors' 42: all four patterns extremal, gap vertex at y equals x and at x equals y, in every map.

### 3.3 C3 (Theorem 1)
Correct. Search: 0 hits at V = 5, 7, 9, 11, 13 (section 4).
Edge Lemma (parenthetical): the pattern argument gives w_xy ∈ {1, 2}, not 1. To finish, note that the link of a non-adjacent edge is a 3- or 4-cycle, so |w_xy| ≤ 1. With that line it is correct (no violation on any random or climbed odd-V map).

### 3.4 C4 (Theorem 2)
Correct after 2.3. The "fact" p_{x−1} ∈ −K_y is right: reduce d = α C_{y−1} + β C_{x−1} ± γ C_x modulo C_x, C_y. Both slots at x are covered in one of the two patterns, the symmetric statement holds at x because parity forces n = 1 there too, and two sectors cannot each contain the other's negative strictly. V = 6 works (b = 1, both slots contain x).

### 3.5 C6 (Lemma A)
I re-derived the translation of (i), (i′) into signs of D·f, the ray structure of λ ∩ K_x, and both "west end" criteria; all agree with the text.
- "It enters K_x through the generator with f > 0" uses (ii′): without it λ could cross both generators.
- "Equality is non-generic": in the application it is impossible, because a generator of one sector on the boundary of the other means a facet determinant ({x±1, x, y±1, y}) vanishes. As a stand-alone six-point lemma it needs that as a hypothesis, together with D_x, D_y ≠ 0.
- `lemmaA.py` codes exactly (i), (i′), (ii), (ii′), (a). Its `straddle` test is equivalent to "λ\* meets the open wedge".

My sampling (3-D formulation, four distributions, 19.2 million samples): the hypotheses hold in 219,633; (a) holds in **0**. Control with the sides at x reversed: (a) holds in 457,832 of 562,497. With (i), (i′) alone, (a) holds in 358,330 samples, so (ii), (ii′) are needed.

### 3.6 C7 (Theorem 3)
- Are (i), (ii) forced? Yes. Slots 2k−1 and 2k+2 at y exist and are '+' for 1 ≤ k ≤ b−1; the first and last slots of x are '+' because the gap at x is y with the same range of k. The sides come out as stated. Eight-point check of 4.2: in 2,509 samples with both edges crossing W_y positively and P_{x±2} on the stated sides of Π_x, (ii) held in all 2,509.
- Distance exactly 4: x − 2 = y + 2 is used twice (first slot of y, last slot of x) with no conflict; V = 8, k = 1 = b − 1 is fine.
- Perturbations are legitimate: moving vectors with ℓ = 0 to ℓ < 0, and then moving points, keeps facet determinants non-zero, keeps deg, and keeps {x, y} a half-space set.

## 4. Searches (my code)

Simulated annealing with restarts on S for the pair (0, d); every hit re-verified with fresh test vectors and then in exact integer arithmetic.

**Positive controls, general maps, even V, even distance** (verified S = 2b / restarts):
V=6 d=2: 2894/2896. V=8: d=2 396/442, d=4 409/542. V=10: d=2 97/348, d=4 39/317. V=12: d=2 4/304, d=4 2/256, d=6 2/313.
For comparison the authors' hill-climb gets 27/986 at V = 8, d = 4.

**C3, odd V, non-adjacent (0 hits everywhere).** Restarts, and how many reached 2b − 1:
V=5 d=2: 216. V=7: d=2 226 (216 reached 3), d=3 235 (183). V=9: d=2 370 (152), d=3 967 (197), d=4 206 (62). V=11: d=2 358 (37), d=3 1382 (17), d=4 261 (21), d=5 256 (5). V=13: d=3 370 (0 reached 9; best 8), d=6 452 (3).

**C4, even V, odd distance ≥ 3 (0 hits everywhere).**
V=6 d=3: 197. V=8 d=3: 459, plus 356 seeded. V=10: d=3 407 + 477 seeded, d=5 399 + 458 seeded. V=12: d=3 1705 + 577 seeded, d=5 1693 + 569 seeded. V=14: d=3 514, d=7 524.
"Seeded" = started from (b, b, 0) maps at even distance (mine and `data/found*.json`), in all rotations and reflections of the labels, then annealed for the odd-distance pair.

**C7/C8, half-space pairs** (points in R³, so {x, y} is a half-space set by construction; 0 hits everywhere). Best |deg| reached:

| V | 2b | d=1 | d=2 | d=3 | d=4 | d=5 | d=6 |
|---|---|---|---|---|---|---|---|
| 6 | 2 | 1 | 1 | 1 | | | |
| 7 | 4 | | 3 | 3 | | | |
| 8 | 4 | 3 | 3 | 3 | 3 (905 restarts) | | |
| 9 | 6 | | 5 | 5 | 5 | | |
| 10 | 6 | 5 | 5 | 5 | 5 (1607) | 5 | |
| 12 | 8 | 6 | 7 | 7 | 7 (1514) | 7 | 7 (1512) |

**Second attack on C7 (and on the open case):** start from (b, b, 0) maps and walk inside {S = 2b}, maximising a continuous half-space margin t\* (t\* > 0 iff {x, y} is a strict half-space set). Half-space reached in 0 of 716 walks (V = 8, 10, 12; d = 2, 4, 6); best t\* = −0.0002. Control, same walk inside {S = 2b − 1}: reached in 22 of 161 walks.

**Reproduction of the authors' logs.** The seven deterministic scripts (`aff`, `planar`, `chk1`, `local`, `lemmaA`, `dist2`, `dist2d`) reproduce byte for byte. The time-budgeted ones (`climbfix`, `aff2`, `affclimb`, `climbpair`) I reran with 40–45 s budgets: same qualitative outcome (zero at odd distance and in mode "two"; hits in the controls except V = 10, d = 4).

## 5. Edge cases, literature, overstatements

**Edge cases.** Distance 3 and 4, x = y ± 3, x = y ± 2 at odd V, V = 5, 6, 7, 8: all covered in section 3 and none fails. Theorem 3 is vacuous at V = 6.

**Every use of "generic".**
| Where | Legitimate? |
|---|---|
| deg, w_T at generic u | Yes (0 dependence on u in 2,400 maps × 3 vectors). |
| §2, same slot not '+' twice | True without genericity. |
| §3, strict containment | Needs 2.3; legitimate by perturbation. |
| §4.1, ℓ < 0 and points in general position | Legitimate; deg and the half-space property are preserved. |
| §4.3, "equality is non-generic" | Automatic from facet determinants. |
| §4.3, D_x, D_y ≠ 0 (planes not vertical) | Not stated; legitimate by perturbing points. |

**Literature.** The setting matches F. Bihan, *Topological degree of fewnomial maps*, arXiv:2610.29808 (October 2026): degree as a signed count over facets of a cyclic polytope, bound |deg F| < ½ min(M(n,N), M(k,N)), sharp for n = 2 or k = 2, largest degree unknown for n, k ≥ 3. I found no link-degree bound, twist formula or pair statement there or elsewhere; C1–C8 look new to me. I read about two thirds of that paper and did a short search only. I did not look for a reference for Lemma W.

**Stated more strongly than proved.**
- Proposition A, first bullet: no proof in the text, and the wrong sign (2.2).
- "Not special to h = 2" (RECORD §0): no argument given.
- Edge Lemma: needs |w_xy| ≤ 1 (3.3).
- "Every intermediate claim checked numerically": not the reflection identities (2.4).
- RECORD §5, "w_M(C) = b, i.e. three consecutive extremal vertices": this is not forced by (b, b, 0) alone. In my 19 stored (b, b, 0) maps at distance 2 (no half-space), w_M = b in 14 and b − 1 in 5. If it is true it must come from the half-space.

## 6. Optional: my own suggestions (unverified by anyone else)

### 6.1 Adjacent pairs: S ≤ 2b − 1 for every map and every V
I believe this short argument settles adjacent pairs unconditionally. It has not been reviewed.

Let x = y + 1 and suppose (b, b, 0). Negating x leaves the fan triangles {y−1, j, j+1} and their signs unchanged but flips the test direction: the pattern p of C is taken at d ≈ −c_x and the pattern p′ of C^{(x)} at −d ≈ +c_x, on the same V − 4 cones. A simplicial cone cannot contain both d and −d (after a perturbation making the coordinates of c_x in each fan basis non-zero). So p and p′ are extremal with disjoint supports.
- **Odd V:** both are the rigid pattern, which is not disjoint from itself. Contradiction.
- **Even V:** disjoint extremal patterns must be k = 0 and k = b, so every slot is covered by exactly one of ±c_x. Reducing modulo C_x in the plane R⁴/span(C_x, C_y): −p_{y−1} ∈ cone(p_j, p_{j+1}) for all j = y+2, …, y−3. So consecutive p_j lie on opposite sides of the line R·p_{y−1}; over the 2b + 1 points p_{y+2}, …, p_{y−2} the side alternates 2b times, so p_{y+2} and p_{y−2} are on the **same** side, and −p_{y−1} ∉ cone(p_{y+2}, p_{y−2}).
  Now do the same at x with the mirrored Lemma W (apex x + 1, direction −C_{x−1} = −C_y, slots j = x+2, …, x−3). Its last slot gives −p_{x+1} ∈ cone(p_{y−2}, p_{y−1}), i.e. −p_{y−1} ∈ cone(p_{y+2}, p_{y−2}) since x + 1 = y + 2. Contradiction.

Numerical support for the intermediate steps (`t_adjacent.py`): the mirrored fan sum equals w_x in 1,200/1,200 maps; the fan at +C_x equals w_y(C^{(x)}) in 1,200/1,200. At odd V = 7, 9, 11, w_y(C) + w_y(C^{(y+1)}) = 2b was never reached. At even V, in 1,112 one-sided extremal maps (V = 6, 8, 10) the patterns were complementary, −p_{y−1} lay in every slot cone, the sides alternated, and p_{y+2}, p_{y−2} were on the same side, in every map. Direct search for S = 2b at distance 1: 0 hits in 2,800 restarts (V = 5…12). At V = 7, 9, 11 the best found was only 2b − 2.

### 6.2 Distance 2 at even V: not settled
I have no proof. Observations that may help:
- The walk inside {S = 2b} gets as close as t\* = −0.0002 to a half-space at V = 8, d = 2 without crossing. The obstruction looks like a closed condition met only in the limit, where a facet determinant degenerates. Examining which determinant goes to zero along such walks might show what the global argument must use.
- w_M = b is not a consequence of (b, b, 0) alone (section 5), so any proof through "three consecutive extremal vertices" must derive it from the half-space.
- In all 19 stored distance-2 examples w_xM = w_yM = w_M. If that is forced, A1 gives w_M(C^{(x)}) = w_M(C^{(y)}) = 0, which is a strong constraint to combine with the alternating-crossing chain.

## 7. What I could not check
- (H), (EP), the "earlier record", the SAT results for V ≤ 12/13, and the earlier referee's counterexamples at V = 12, 14: not in the package. My own controls confirm (b, b, 0) at even distance for V = 6, 8, 10, 12.
- Lemma W, A1, A2 were assumed as instructed; I only read W's proof and tested all three numerically.
- Numerical evidence is thin for V ≥ 13: the search rarely reaches even 2b − 1 there, and at V = 12 the control hit rate is about 1%. The case for large V rests on the proofs.
- The proofs were checked by reading, not formalised. RECORD §5 was not checked beyond rerunning its scripts.
- Exact arithmetic was used for C5 and for verifying hits; pattern and structure checks (C2) are floating point with a consistency test against w_y.
