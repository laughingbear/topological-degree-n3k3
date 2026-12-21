# Batch 92 cold review: Lemma T, Theorem A (adjacent screws), Consequences, Theorem B (twists), Proposition C

Referee came to this cold. The only files read were the three named files and the certified code. That code was copied to `ref/lk/` and not modified. All new code and logs are in `/home/claude/review92/ref/`.

## 1. Verdicts

| Item | Verdict |
|---|---|
| Lemma T (disjoint-projection form) | **CONFIRMED.** Re-derived in full. The sign is fixed by the orientation convention. One wording point: "thin tube" is not needed (see 3.1). |
| Lemma T, crossing form (lk = ad − N_below) | **SKETCH, as the prover says.** The slide argument is right in outline. The sign of each jump is not derived. |
| Theorem A: π(P) ∩ π(AP) = ∅ | **CONFIRMED.** Every line re-derived, including the odd-V and boundary cases. Interval-arithmetic certificates for V = 5..200, two independent methods. |
| Theorem A: x(P(V; r, r+1)) = r(r+1) | **CONFIRMED** (Theorem A plus Lemma T). The certified lk code agrees on all 1482 adjacent screws with V = 5..80. |
| Theorem A: range 1 ≤ r < V/2 − 1 | **CONFIRMED** at both ends. r = 1 works for V ≥ 5. The top end is r = n − 2 for even V (a = 1) and r = (V−3)/2 for odd V (a = ½). r + 1 = V/2 is rightly excluded, because the z-step would be π. |
| Cons. 1: x(R_V) = (n−1)(n−2), every even V ≥ 6 | **CONFIRMED.** R_V = P(V; n−1, n−2) is Theorem A with z of frequency r + 1 = n − 1 and r = n − 2. That is in range exactly when n ≥ 3. V = 6 is included (R_6 = P(6; 2, 1), x = 2). |
| Cons. 2: limit point (¼, 0) is a theorem | **CONFIRMED,** given the reviewed x₂(R_V\*) = 4 for V ≥ 10. |
| Cons. 3: exact P(4k; k, k+1) disjoint from its antipode, x = k(k+1), every k ≥ 2 | **CONFIRMED.** r = k < 2k − 1 ⇔ k ≥ 2. The certified code agrees for k = 2..20. |
| Cons. 4: x(M_V) = 2 includes V = 5 | **CONFIRMED.** M_5 = P(5; 1, 2), r = 1 < 3/2. |
| Theorem B: x₂ = 2ρ(ρ−1) under G₂ < (n/(ρ−1) − 2)ε | **CONFIRMED.** Every step re-derived. Lemma-free interval certificates of the disjointness on all 237 criterion cases with V ≤ 80. The certified code agrees with 2ρ(ρ−1) on all 342 cases with V ≤ 80, inside and outside the criterion. |
| Theorem B: "holds for every ρ ≤ n/4 + ½" | **CONFIRMED** (a two-line proof, see 3.4). The numerical maxima 7, 16, 33, 129, 643 at n = 20, 50, 100, 400, 2000 are reproduced in interval arithmetic. The set of good ρ is an initial segment for every n ≤ 300. |
| Theorem B, "beyond the criterion" (NUMERICAL) | **Reproduced:** 182 cases, 174 disjoint, and the same 8 exceptions. **Minor disagreement:** I find 4 crossings per edge of P (2 against AH, 2 against AQ), so 4V in total, or 2V per half. The prover says 2V in total. Float count only. |
| Proposition C (SKETCH) | **Statement not refuted.** On all 1948 disjoint screws in `b91scan.json`, x ≤ rs. rs − x ≡ 0 (mod 2V) except in the 283 odd-V, both-odd screws, where it is ≡ V. **The sketch has a genuine gap in the class where r/g and s/g are both odd:** there the double points are not transverse (see 3.5). The prover's own check example (14; 2, 6) is in that class. |

## 2. Steps I could not verify

- **Lemma T, crossing form.** The prover writes "I calibrated the sign numerically, not by hand." I did not derive the sign of the jump either. Only the outline is checked (3.1).
- **Proposition C, "every crossing contributes the same sign to N_below".** I proved the monotonicity it rests on (3.5). I did not prove the step from "larger ρ ⇔ larger slope" to "the same sign", because that needs the sign convention of the crossing form. It also fails to apply where π(AP) has a vertex on π(P) (3.5).
- **Proposition C, the check "D = 36, 28, 120".** I confirmed D = 36 on (18; 5, 8). For (14; 2, 6) my float count gives 14, not 28. That screw has vertex-type double points, so my sign-change counter is unreliable there. I did not resolve it. (30; 4, 12) is in the same class, and my count gave 120 there.
- **"Geometric picture for R_V".** The sentences about great circles touching at ±p_j and slope-2 chords were not checked. They are not used in the proof.
- **"Independent Gauss-integral … six of them" and the prover's float sampling.** Not re-run. My own checks replace them.

## 3. Derivations

### 3.1 Lemma T (PROVED)

- On S³ ∖ (C_z ∪ C_w), ρ ↦ ρ + T is a diffeomorphism that fixes π. So K_T = K + T and L_{−T} = L − T stay disjoint for all T, because their projections are disjoint. Hence lk(K, L) = lk(K_T, L_{−T}).
- For T large, K_T ⊂ U = {|z| > |w|}, which is an open solid torus around C_z, and L_{−T} ⊂ W = {|w| > |z|}.
- U deformation retracts onto C_z, so in U the curve K_T is homologous to (winding of arg z)·C_z = a·C_z. Likewise L_{−T} ~ d·C_w in W.
- Since U ∩ L_{−T} = ∅ and W ∩ C_z = ∅, bilinearity gives lk = a·d·lk(C_z, C_w). Sliding the other way gives b·c·lk(C_z, C_w).
- Independently, the algebraic intersection number of the classes (a, b) and (c, d) on T² is ad − bc. Disjoint closed curves, embedded or not, have algebraic intersection 0. So ad = bc, and the closing sentence is used correctly.
- **Sign.** lk(C_z, C_w) is one universal ±1. Smooth C_{r,s} and AC_{r,s} lie on ρ = 0, have class (r, s), and have disjoint projections exactly when r/g and s/g are not both odd (a common point needs rt ≡ st ≡ π). The lemma gives lk(C_z, C_w)·rs, so the convention lk(C_{r,s}, AC_{r,s}) = rs forces lk(C_z, C_w) = +1. So does the convention "record screws have x > 0" applied to Theorem A's R_V. The answer is **a·d (= b·c), with sign +**.
- **Hypothesis "avoiding C_z ∪ C_w".** The chord from 1 to e^{iφ} with φ ∈ (0, π) misses 0. Every application here has both steps in (0, π), so the hypothesis holds.
- **Numerical sanity check** (`lemmaT_test.py`, certified-float lk): 400-gons with ρ varying strongly along each curve, classes (1,2)/(2,4), (1,2)/(1,2) shifted by (π, π), (3,1)/(3,1), (1,0)/(2,0), (2,−1)/(−2,1), (0,1)/(0,3), (2,3)/(4,6). The results were lk = ad in every case: 4, 2, 3, 0, 2, 0, 12.
  - A first run with a shift lying along the curve direction (coinciding projections) gave lk = 0 against ad = 4. This only illustrates that the hypothesis is needed.
- **Crossing form (SKETCH).** During the slide, K_T meets L_{−T} exactly when, over a crossing q of the projections, ρ_K(q) + T = ρ_L(q) − T for some T > 0, that is when ρ_K(q) < ρ_L(q). Each such passage changes lk by ±1, with the sign given by the local torus crossing sign. That gives lk = ad − (signed N_below). I did not fix the sign convention.

### 3.2 Theorem A (PROVED; matches the prover except for the remarks below)

**Parametrisation.**
- The point of the chord from 1 to e^{iφ} with parameter u ∈ [−1, 1] is e^{iφ/2}(cos(φ/2) + iu·sin(φ/2)). Its argument is φ/2 + arctan(u·tan(φ/2)).
- Both coordinates use the same u, since the chord parameter in R⁴ is shared and renormalising to S³ does not change arguments. So tan α₂ = (tan(φ₂/2)/tan(φ₁/2))·tan α₁, where α_i = arg − (start + φ_i/2).
- With φ₁ = (r+1)ε = π − aε and φ₂ = rε = π − bε, the prover's y satisfies α₁ = y − π/2 and α₂ = Ȳ − π/2. Then tan(φ_i/2) = cot(aε/2), cot(bε/2), and −cot Ȳ = (tan(aε/2)/tan(bε/2))·(−cot y). So tan Ȳ = K·tan y with K = tan(bε/2)/tan(aε/2). K > 1 because 0 < aε/2 < bε/2 < π/2, which needs r ≥ 1.
- Endpoints: Ȳ(aε/2) = bε/2 gives the start vertex, and Ȳ(π − aε/2) = π − bε/2 gives the end vertex jφ₂ + φ₂. Both confirmed.
- For odd V, a is a half-integer, but nothing in the parametrisation uses integrality.
- A form with no branch problems (used in the code): Ȳ(y) = y + g(y), with g(y) = arctan[(K−1)·sin y·cos y / (1 + (K−1)·sin²y)]. The denominator is ≥ 1, and |g| < π/2.

**Facts about Ȳ.**
- Ȳ′ = K/(1 + (K−1)sin²y). This is even, π-periodic, and strictly decreasing on [0, π/2], hence strictly concave there.
- Ȳ is odd, and Ȳ(π − t) = π − Ȳ(t).
- **Chord rise.** Put R(c) = Ȳ(c + X/2) − Ȳ(c − X/2). Then R′(c) = f(sin²(c + X/2)) − f(sin²(c − X/2)) with f decreasing, and sin²(c + X/2) − sin²(c − X/2) = sin 2c·sin X. So for X ∈ (0, π), R decreases on (0, π/2) and increases on (π/2, π), **for all c, not only for chords inside J**. Also R(π − c) = R(c).
- Hence on the admissible centres [aε/2 + X/2, π − aε/2 − X/2], which form a non-empty interval symmetric about π/2:
  - the maximum is at the two ends, i.e. the chord starting at aε/2;
  - the minimum is at c = π/2, which is always admissible.
  - The lower bound in the case m̃ = μ is in fact a global minimum, so admissibility does not matter there.

**Fact G.**
- On (aε/2, π/2]: strict concavity with Ȳ(0) = 0 puts the graph strictly below the secant line through (0, 0) and (aε/2, bε/2) beyond its second point. So g(y) < (b/a − 1)y = y/a.
- On [π/2, π]: g(π − t) = −g(t), and g ≥ 0 on [0, π/2] by concavity, since Ȳ(π/2) = π/2. So g ≤ 0 < y/a.
- Strictness is used only on the first range. Nothing depends on a ≥ 1, so a = ½ is covered.

**Reduction.**
- Z_V acts on the torus by the translation (φ₁, φ₂), and A by (π, π). So it is enough to compare edge 0 of P with edge m of AP, closed edges, vertices included.
- X ≡ mφ₁ + π = (m+1)π − maε and Y ≡ (m+1)π − mbε (mod 2π), as stated.
- These expressions are V-periodic in m: shifting m by V changes them by π(V − 2a) = 2π(r+1) and π(V − 2b) = 2πr. So m may be replaced by any representative.
- **X = 0.** It forces Y = 0, hence mε ≡ 0, so m = kV. Then X ≡ π + 2πk(r+1) ≡ π, a contradiction, correct for odd V too.
- **Exchange.** If q ∈ P₀ ∩ AP_m, then g^{−m}Aq ∈ P₀ ∩ AP_{−m}, with the parameters swapped. So (X, m) ↦ (−X, −m), consistent with the congruence. Both signs of m̃ are treated afterwards, so nothing is lost.
- **Bounds.** 0 < X ≤ π − aε gives 0 < Y ≤ π − bε, so Y − X ∈ (−(π − aε), π − bε). Hence |Y − X| < π strictly, and |m̃| < V/2 strictly. No boundary value can occur for odd or even V.
- m̃ = 0 gives X ≡ π with 0 < X < π, impossible.

**Case m̃ = −μ.**
- Y = X + με ≤ Ȳ(y₁) − bε/2, so g(y₁) ≥ (μ + ½)ε.
- y₁ = X + aε/2 ≡ (1 − μ)π + (μ + ½)aε (mod 2π), so y₁ ≡ (μ + ½)aε (mod π).
- j ≥ 0: if j < 0 then y₁ ≥ (μ + ½)aε + π > π, impossible.
- Fact G then gives a contradiction, because y₁ ∈ (aε/2, π].

**Case m̃ = μ.**
- Y = X − με ≥ π − 2Ȳ(y*), so g(y*) ≥ με/2.
- π − X ≡ −μπ + μaε (mod 2π), so y* = μaε/2 − Nπ/2 with N = μ − 2k ≡ μ (mod 2). This is a direct derivation; the prover's integrality remark for odd V is not needed.
- N ≥ 0: if N < 0 then y* > π/2.
- If y* > aε/2, Fact G gives the contradiction.
- If y* = aε/2, then g = ε/2 forces μ = 1 and N = 0, against N ≡ μ (mod 2). Correct.

**Conclusion.**
- P and AP have class (r+1, r), each edge advancing the arguments by φ₁ and φ₂, V edges in all. Lemma T gives x = (r+1)·r > 0, in the stated orientation.
- **No gap found.** Vertices are included because J is closed. m ≡ 0 is excluded by m̃ ≠ 0, and m ≡ ±1 is not special.
- Touching without crossing is excluded, because the argument excludes every common point of the closed edges, and the certificates below show strict separation.
- V = 5, 6, 7, 8 are covered by the certificates.

**Where the margin is small.** The margin is smallest at r = r_max, m = ±2. Its size relative to ε falls like about 55–120/V² (0.0015ε at V = 199 for odd V; 0.0030ε at V = 200 for even V). So float sampling becomes unreliable for large V, but the proof does not care.

### 3.3 Consequences
- They follow directly from Theorem A, as stated in the table.
- They are consistent with the reviewed x ≡ rs (mod 2V) and with x(R_V) ≤ rs + 3.5n: Theorem A gives the residue 0 and the lowest admissible value.
- The batch-91 statement "the crude lower bound is open" is now superseded, because Theorem A gives the value directly.

### 3.4 Theorem B (PROVED; matches the prover)

**Projection formulas.**
- Edge 0: tan F₁ = κ₁·tan α, κ₁ = tan(φ₂/2)/tan(φ₁/2).
- Skip edge: steps 2φ₁, 2φ₂, tan F₂ = κ₂·tan α′, κ₂ = tan φ₂/tan φ₁.
- Both are as in 3.2. "Needs φ₂ < π/2" is right: the skip w-step 2φ₂ must be below π, which is equivalent to ρ < n/2, the stated range.

**Congruences.** α − α′ ≡ (k + ½)φ₁ + π and F₁ − F₂ ≡ (k + ½)φ₂ + π. Subtracting gives (k̃ + ½)ε. Replacing k by k̃ = k + jV is harmless in the first equation, because Vφ₁ = 2π(ρ−1).

**Bound on g₁.**
- F₁′ = κ₁/(cos²α + κ₁²sin²α), with end value sin φ₂/sin φ₁ (algebra checked) > 1, since φ₁ < φ₂ < π/2.
- So g₁ is increasing, odd, with end value ε/2.

**Bound on g₂.**
- The end slope is sin 2φ₂/sin 2φ₁. It is ≥ 1 exactly when φ₁ + φ₂ ≤ π/2, that is 2ρ − 1 ≤ n/2. Then g₂ is monotone and |g₂| ≤ ε.
- Otherwise max(arctan κt − arctan t) = arctan((κ−1)/(2√κ)), attained at t = 1/√κ. This bounds |g₂| in either case.

**Endgame.**
- |α − α′| ≤ 3φ₁/2 and |k̃ + ½|φ₁ ≤ (½ + G₂/ε)φ₁ < π − 3φ₁/2 make "within 3φ₁/2 of an odd multiple of π" impossible.
- Strict inequality suffices. The criterion is exactly (2 + G₂/ε)φ₁ < π.

**Classes.** H and Q have n edges of z-step 2φ₁, so each winds 2π(ρ−1) in z and 2πρ in w: class (ρ−1, ρ). Lemma T gives (ρ−1)ρ for each half.

**Transfer to Γ\*.** (−1)^j = e^{inθ_j}, so Γ\* = conj P(V; ρ, ρ−1). Conjugation and the coordinate swap preserve orientation, commute with A, and preserve vertex labels, hence the halves.

**Range ρ ≤ n/4 + ½.** It gives 2ρ − 1 ≤ n/2, so G₂ = ε. The criterion becomes n/(ρ−1) > 3, and ρ − 1 ≤ n/4 − ½ < n/3.

### 3.5 Proposition C

**What the scan shows** (`b91scan.json`, 1948 disjoint screws, 0 < r < s < V/2, V = 7..40):
- x ≤ rs on every screw, with 0 counterexamples.
- rs − x ≡ 0 (mod 2V) on all 819 even-V screws and on the 846 odd-V screws that are not both odd.
- rs − x ≡ V (mod 2V) on the 283 odd-V both-odd screws.
- So "(rs − x)/V is a non-negative integer" holds on all 1948.

**Proved piece of the sketch (PROVED).**
- Along a chord with steps φ₁ ≠ φ₂ in (0, π), d/d(u²) of log(|z|²/|w|²) has the constant sign of sin((φ₁ − φ₂)/2)·sin((φ₁ + φ₂)/2). So ρ is strictly monotone in |u|.
- The torus slope κ/(cos²α + κ²sin²α) is strictly monotone in |α|, hence in |u|.
- All edges of P and AP are torus translates of one graph with one ρ-profile. So at a double point the strands' distances from their midpoints d₁ ≠ d₂: equality would give equal ρ at the same torus point, so P would meet AP.
- Hence the slopes differ and the crossing is transverse, **provided neither strand is at a vertex**.

**The gap (found by computation).**
- Suppose r/g and s/g are both odd, so that −C(θ) = C(θ + α) for some α.
- Then for these screws the vertex −p_j of AP projects to the midpoint of an edge of P. The midpoint of a chord projects to the average of the endpoint arguments, which is C(θ_mid).
- Example: (15; 1, 3), where the minimum torus distance is 3e−16 (`dbg15.log`): P edge 4 at u = ½ against an AP vertex.
- So in this class the double points sit at corners of π(AP). Both the transversality argument and the count D need a vertex convention.
- My float counter (D_pred = V·c₀/2) matches rs − x on **all 629** disjoint not-both-odd screws with V ≤ 30. It fails, or gives non-integers, on 71 both-odd screws.
- The prover's check (14; 2, 6) belongs to this class.

**To make the sketch a proof:**
1. prove the crossing form of Lemma T with an explicit sign;
2. compute the local sign at a transverse crossing from "larger ρ ⇔ larger slope", using the direction of each strand (both have positive z-step, and the w-direction has the sign of s);
3. treat vertex double points (the both-odd class) separately, by a local perturbation argument or by excluding the class;
4. show D ≥ 0 as a count, not just a residue.

## 4. Computations

All of these are in `/home/claude/review92/ref/`.

| File | What | Arithmetic | Result |
|---|---|---|---|
| `thmA_torus.py`, `.json`, `.log` | Theorem A disjointness, edge 0 vs every AP edge. **CF**: closed-form range [π − 2Ȳ(y\*), Ȳ(aε/2 + X) − bε/2], using the chord-rise lemma that I proved. **BB**: lemma-free branch and bound over the chord centre | Exact rationals for the angle constants (units of π); mpmath.iv intervals, 30 digits | CF: all 9702 (V, r) with V = 5..200 certified. BB: all 2352 with V = 5..100 certified. No failure |
| `xcheck.py`, `.log` | x(P(V; r, r+1)) and x(P(V; r+1, r)) vs r(r+1), V = 5..80 | Certified-float lk code (batch 90–91) | 1482 cases, 0 Deg, 0 mismatch |
| `lemmaT_test.py`, `.log` | Lemma T on non-screw curves with varying ρ | Certified-float lk | lk = ad on all 7 |
| `thmB.py`, `thmB.json`, `thmB.log` (V ≤ 60), `thmB80.log` (V ≤ 80) | Criterion; lemma-free BB disjointness of π(P) from π(A(H∪Q)); float sign-change crossings where not certified; certified x₂ of the twist, of P(V; ρ−1, ρ) and of P(V; ρ, ρ−1) | Intervals for criterion and BB; float for crossing counts; certified-float lk | V ≤ 60: 182 cases, criterion holds on 129, disjoint on 174, exceptions (38, 9), (42, 10), (46, 11), (50, 12), (54, 13), (56, 13), (58, 14), (60, 14) with 2 crossings against k = 2 and k = V − 3 each. V ≤ 80: 342 cases, criterion holds on 237, every criterion case certified disjoint, x₂ = 2ρ(ρ−1) on all 342 (all three variants) |
| `thmB_range.py`, `.log` | The set of ρ satisfying the criterion, n = 5..300 and n = 400, 2000 | Intervals | Initial segment for every n tested; ρ ≤ n/4 + ½ never fails; maxima 7, 16, 33, 129, 643 |
| `propC_D.py`, `.log` | Scan test of x ≤ rs and residues; float count of torus double points vs rs − x (V ≤ 30) | Integers from scan; **float** sign-change counts (N = 4000 per pair) | As in 3.5 |
| `dbg15.py`, `.log` | Locating the vertex-over-midpoint double point of (15; 1, 3) | **Float** sampling | Distance 3e−16 |

The certified-float lk code and its correctness are from batches 90–91. I did not re-certify the code itself.

## 5. Unfinished / not checked

- The sign convention of the crossing form of Lemma T, and hence Proposition C as a proof.
- Proposition C in the both-odd class (vertex double points). In particular, D = 28 for (14; 2, 6) is not confirmed.
- The prover's count "2V in total" crossings on the 8 Theorem-B exceptions: my float count says 4V (2V per half).
- The "geometric picture for R_V" paragraph.
- Theorem B and the CF/BB checks beyond the stated V ranges. The proofs are general; the checks are finite.
- Section (a) of the reply asks for "Γ_k\*: disjointness of P(4k; k, k−1) from A(H ∪ Q)". Not checked; it is not a claim.

## 6. Do not build on

- Proposition C (x = rs − D) as proved. It is a sketch: the statement holds on the scan, but the argument has the vertex gap in the both-odd class and an underived sign.
- The crossing form of Lemma T, until its sign is derived.
- x₂(Γ\*) = 2ρ(ρ−1) for ρ beyond the criterion (about 0.32n < ρ < n/2), and at ρ = n/2 (Γ_k\*). This is numerical only; disjointness fails on 8 cases with V ≤ 60.
- Any float sampling of the Theorem A projections at large V. The separation is only about 100ε/V² near r = r_max, m = ±2.
