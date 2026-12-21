# Batch 93 cold review: Lemma T′, Theorem C, Theorem B⁺ and its Consequences

I came to this cold and read only the files named in the task. The certified lk code was copied to `ref/lk/` and not modified. All new code and logs are in `/home/claude/review93/ref/`.

## 1. Verdicts

| Item | Verdict |
|---|---|
| **Lemma T′** (lk = ad − N_below = bc + N_above) | **CONFIRMED WITH FIX.** I derived the sign from a local model and got the same answer (3.1). The "independent check" in the claims is in fact a complete proof of the sign. The frame determinant is +2, as claimed. **Fix (hypothesis):** as written, K and L are "closed C¹ curves". The applications are to polygons, which are not C¹ in S³. The proof only needs K and L to be piecewise C¹ and disjoint, off the core circles, with finitely many crossings of the projections, each transverse with well-defined nonzero tangents. Restate it that way. The numerical test agrees on 19 of 19 configurations. |
| **Theorem C** (x = rs − D ≤ rs, 0 < s < r < V/2, P ∩ AP = ∅) | **CONFIRMED.** Every step re-derived: the parametrisation, the exact slope identity (rational sympy check), monotonicity, C¹ at vertices with nonzero speed, transversality, the sign, the vertex cases, and the classes. Float count of D on all 1948 disjoint screws of `b91scan.json`: rs − x = D on 1948 of 1948, including the both-odd class, (14; 2, 6) (D = 28), (30; 4, 12) (D = 120), (15; 1, 3) (D = 15) and (7; 1, 3) (D = 7). |
| Theorem C, Remark 1 (both-odd class) | **REFUTED AS STATED; harmless to the theorem.** The sentence "For V even such screws have P = AP" is false. For V even with r/g, s/g both odd, P = AP iff v₂(V) > v₂(g) (= v₂(r) = v₂(s)). Otherwise P ≠ AP, and P can be disjoint from AP: (14; 2, 6) has g = 2, v₂(14) = 1, x = −16. **Correct statement:** the proof of Theorem C uses nothing about the class, so it covers every disjoint screw, including (14; 2, 6) and (30; 4, 12), whose double points include vertex-on-midpoint points (V/g odd). The odd-V part of the remark is correct. |
| Theorem C, Remark 2 (other signs) | **CONFIRMED.** Conjugating one coordinate reverses the orientation of S³, so x(P(V; r, −s)) = −x(P(V; r, s)). In the scan, xneg = −x on all 1948 disjoint screws, so the requested "mixed-sign" test is the same test as x ≤ rs. |
| Theorem C, Remark 3 (D = number of unordered double points) | **CONFIRMED.** (θ, θ′) is a double pair iff (θ′, θ) is, and exactly one of the two orders has ρ_P < ρ_AP. Numerically, the count of pairs with ρ_P > ρ_AP equals D on all 1948 screws. |
| Theorem C, "agrees with your tabulation: x = rs − D on all 1260 cases" | **NOT CHECKED.** I do not have that tabulation. |
| Theorem C, "every double point at a vertex for s = r+2 with r and V odd" | **DOUBTFUL (float).** On the 81 disjoint screws of this type with V ≤ 40 my count finds non-vertex double points on 3 of them: (31; 13, 15), (35; 15, 17), (39; 17, 19). In each, 2 of the 6 double points per edge of P are at a vertex and 4 are interior (for example ρ_P = −1.310 against ρ_AP = −1.431). rs − x = D still holds on all three. This is a side remark about data, not part of the theorem. |
| **Theorem B⁺**, Step 1 (triangles suffice) | **CONFIRMED.** The step needs V even. |
| Theorem B⁺, Step 2 (det = 2D) | **CONFIRMED WITH FIX (normalisation only).** det[p_{t₁}, …, p_{t₄}] = 2D holds exactly for the unit-modulus vectors (e^{i(γ−x₀)t}, e^{i(γ+x₀)t}) in real coordinates. With the brief's 1/√2 normalisation the determinant is D/2. Either way the constant is positive and the same for every quadruple, and the identity holds for all real t₁, …, t₄, ordered or not (exact sympy). The three special cases D₀₁, D₀₂ = 2Φ and D₁₂(m) = D₀₁(m−1) are exact. |
| Theorem B⁺, Step 3 (Diagonal Lemma) | **CONFIRMED.** Every line re-derived (3.3). Two unstated points, both harmless: the case e = 1 is trivial (g ≡ 1, equality), and "strictly decreasing on (0, π/e]" needs e ≥ 2, which is also what gives cos y > 0 on [π/2e, π/e]. Interval arithmetic: all (N, e, q) with N = 2..300, 8,955,050 cases, no failure. The equality cases are certified as equalities and the strict cases as strict; the smallest certified margin is 3.29·10⁻⁴ at (N, e, q) = (300, 2, 2). |
| Theorem B⁺, Step 4 (positivity of the three minors) | **CONFIRMED.** Every hypothesis of each application was checked for every m in range (3.4). The equality analysis is right; it silently uses V ≠ 6, which is vacuous because ρ ≥ 2 forces V ≥ 8. Interval arithmetic: D₀₁, D₀₂, D₁₂ > 0 on every case with even V ≤ 120. |
| Theorem B⁺, Step 5 (AP ∩ Δ₁ = ∅) | **CONFIRMED.** In both determinant identities the two coefficients enter with the same sign. The four special values of m were checked one by one, and so was the repeated-vector bookkeeping. Independent certification by a kernel sign test that does not use the minors' formula: even V ≤ 120, all 841 (V, ρ), no failure. |
| Theorem B⁺, endpoint ρ = n/2 | **CONFIRMED.** γ = π/2 − x₀ < π/2. q = n − 1 is allowed in the N = n lemma and is not in {1, V−1} for the N = V lemma. The equality case of Φ resolves with the sign as claimed. The torus projection is not used. V = 8, 12, …, 80 are also checked with the certified lk code. |
| Theorem B⁺, conclusion x₂ = 2x = 2ρ(ρ−1) | **CONFIRMED.** The certified lk code gives x(P), lk(P, AH), lk(P, AQ), lk(Γ\*, AH\*), lk(Γ\*, AQ\*) = ρ(ρ−1) each, and x(P(V; n−ρ, n−ρ+1)) = (n−ρ)(n−ρ+1), on all 361 cases with even V = 8..80 and 2 ≤ ρ ≤ n/2: 0 Deg, 0 mismatch. |
| Cons.: all of (E) (x = r(r+1), x₂(Γ\*) = 2ρ(ρ−1), n/2 ≤ r ≤ n−2) | **CONFIRMED.** "§6.3 of the brief" does not exist in brief v6. The intended reference is §6 item 3 / (E) of §4. |
| Cons.: x₂(Γ_k\*) = 2k(k−1), x(Γ_k) = k(k+1), every k ≥ 2, stable under small generic perturbation | **CONFIRMED.** The disjointness statements needed are listed in 3.6; all of them are proved. |
| Cons.: (J_α) false for every α > 3/2, unconditionally | **CONFIRMED** (given the reviewed 5.3 of the note). The algebra checks. |
| Cons.: x₂(M_8) = 4 | **CONFIRMED.** |
| Cons.: S = 0 for these twists, every I(Γ₁, AΔ_j) = 0 | **CONFIRMED** for a sufficiently small generic perturbation. |
| Cons.: the torus crossings of the 8 crossing cases "are forced to cancel" | **CONFIRMED WITH CAVEAT.** Given Lemma T′, the signed counts satisfy N_below = N_above = 0 for each half. This needs the crossings of π(P) with π(AH), π(AQ) to be transverse, which I did not check. |
| "Correction: 4V crossings in total" | **NOT RE-CHECKED.** It agrees with the batch-92 referee's float count. |

## 2. Steps I could not verify

- "This agrees with your tabulation: x = rs − D on all 1260 cases". I do not have that tabulation. My own independent count covers the 1948 disjoint screws with V ≤ 40.
- "every double point at a vertex for s = r + 2 with r and V odd". My float count contradicts it on 3 screws (see the verdict table). I did not resolve this by exact arithmetic.
- "Checks (float)" of the claims (4000 random det cases, the Diagonal Lemma for N ≤ 160, convex-hull test for V ≤ 160). I did not re-run them; my own checks replace them.
- In the 8 crossing cases: transversality of the crossings, and their number (4V).
- The certified lk code itself was not re-certified; it is from batches 90–91.

## 3. Derivations

### 3.1 Lemma T′ (PROVED; same formula as the claim)

- **Local passage (first principles).** In R³ with the positive frame (x, y, h), let L be the x-axis, t_L = +x̂, and let K have a strand with t_K = +ŷ.
  - Moving the strand from h = −1 to h = +1 changes lk(K, L) by lk(loop, L). The loop goes along +ŷ at h = +1 and back along −ŷ at h = −1, which is clockwise in the (y, h)-plane.
  - Its spanning disk then has normal −x̂, so L meets it with sign −1.
  - ε = det(t_K, t_L) = det((0, 1), (1, 0)) = −1.
  - So an upward passage changes lk by ε, as claimed.
- **Slides.** Sliding K up: lk(K_T, L) = lk(K, L) + N_below = ad. Sliding K down passes the crossings with ρ_K > ρ_L downward, each changing lk by −ε: lk(K, L) − N_above = bc.
  - Hence **lk(K, L) = ad − N_below = bc + N_above.**
  - Here ρ = log(|z|/|w|), ε = sign det(t_K, t_L) in the (arg z, arg w) frame, the orientation is the one with lk(C_z, C_w) = +1 (the brief's and the code's), and K, L have classes (a, b), (c, d).
- **The sign is forced.** Write the passage sign as s·ε. The two slides give ad − bc = s·(N_below + N_above). The torus intersection number is Σε = ad − bc (check: (1, 0) against (0, 1) has one crossing, ε = +1). So s = +1 whenever ad ≠ bc. Since s is a universal local constant, s = +1 everywhere. So the claim's "independent check" is a full proof of the sign, and the frame computation is not needed. I verified it anyway: det[e₁+e₃, e₂, e₄, e₁−e₃] = +2.
- **Hypothesis.** The passage sign is the local degree of (T, θ, θ′) ↦ (πK(θ) − πL(θ′), ρ_K(θ) + T − ρ_L(θ′)). It needs only that the projections have transverse, well-defined tangents at each crossing. So "C¹ curves" should be replaced by the hypothesis stated in the verdict table (piecewise C¹, finitely many transverse crossings with tangents).
- **Numerical test** (`lemmaTprime_test.py`, `.log`; certified-float lk; FLOAT crossing count):
  - 7 designed and 12 random pairs of 1200–1500-gons with strongly varying ρ.
  - Classes include ad ≠ bc and negative entries.
  - lk = ad − N_below = bc + N_above in all 19 cases.

### 3.2 Theorem C (PROVED; matches the claim)

- **Parametrisation.**
  - The chord point between e^{∓iφ/2} at parameter τ is cos(φ/2) + iτ·sin(φ/2). This gives tan α = τ·tan(φ₁/2) and tan β = τ·tan(φ₂/2).
  - |z|² ∝ cos²(φ₁/2) + τ²sin²(φ₁/2), and similarly for |w|² with φ₂.
- **Slope identity (exact).** dβ/dα = (sin φ₂/sin φ₁)·|z|²/|w|² = M·e^{2ρ}, with e^ρ = |z|/|w|. Checked in rational form with u = tan(φ₁/2), v = tan(φ₂/2); the difference simplifies to 0 (`slope_rational.py`).
- **Monotonicity.** d(|z|²/|w|²)/d(τ²) has the sign of sin((φ₁−φ₂)/2)·sin((φ₁+φ₂)/2) > 0. So ρ is strictly increasing in |τ|, and ρ = 0 at the vertices (|τ| = 1). That is its maximum, which is consistent with "increasing in |τ|".
- **Regular C¹ projection.** dα/dτ = k₁/(1 + τ²k₁²) > 0, so the speed is nonzero. Both edges at a vertex have slope M and positive dα. So π(P) is the graph of a C¹ function β(α) on the r-fold lift.
- **Transversality and finiteness.** The slope is the same function M·e^{2ρ} on every edge of P and of AP, because AP has the same step angles. Equal slopes at a common projected point would mean equal (θ₁, θ₂, ρ), i.e. a common point of P and AP, which is excluded. Transverse crossings of compact curves are finite in number.
- **Sign.** t = (1, slope) for both curves, so ε = sign(slope_AP − slope_P) = +1 exactly when ρ_P < ρ_AP. Numerically: at all 684 edge-0 roots with V ≤ 30 (296 of them at a vertex), the sign and the identity slope = M·e^{2ρ} hold (`thmC_slope.log`).
- **Vertex cases.** As claimed. The vertex rule is automatic, because the C¹ graph has no corners.
- **Classes.** P and AP both have class (r, s), so ad = rs and x = rs − N_below = rs − D.
- **Consistency.** N_above = −D, and N_above + N_below = 0 = ad − bc.

### 3.3 Diagonal Lemma (PROVED; matches the claim)

- **Reduction e ↦ N − e.** sin((N−e)qX) = sin(qπ − eqX) = ±sin(eqX), and sin((N−e)X) = sin(eX).
- **Reduction q ↦ N − q.** sin((N−q)X) = sin(qX), and sin(e(N−q)X) = ±sin(eqX).
- Both reductions preserve both sides exactly, absolute value included, for any e and q. So take 2 ≤ e with eX ≤ π/2, and y = qX ∈ [X, π/2]. (e = 1 is the trivial equality case.)
- **Monotonicity of g(y) = sin(ey)/sin y.** g′ has the sign of e·cos(ey)·sin y − sin(ey)·cos y.
  - On (0, π/2e) this is < 0, because tan(ey) > e·tan y for e ≥ 2.
  - On [π/2e, π/e] we have cos(ey) ≤ 0 and cos y > 0 (since π/e ≤ π/2). The two terms never vanish together, so g′ < 0.
- **Case y ≤ π/e.** 0 ≤ g(y) ≤ g(X), with equality iff y = X.
- **Case y ≥ π/e.** |g(y)| ≤ 1/sin y ≤ 1/sin(π/e) < 1/sin(π/2e) = g(π/2e) ≤ g(X).
  - The last step uses X ≤ π/2e (that is, eX ≤ π/2) and the monotonicity on (0, π/e].
  - This case is strict.
- **Equality** holds only if e or q lies in {1, N−1}.

### 3.4 Minors (PROVED; matches the claim)

- **D₀₁(m) > 0 for 2 ≤ m ≤ V−2.**
  - Use N = V, X = x₀, e = m, q = 2ρ−1 ∈ [3, n−1]. Neither e nor q lies in {1, V−1}, so the inequality is strict.
  - Since sin(mx₀), sin γ > 0, this is equivalent to D₀₁ > 0.
- **Φ(m) > 0 for 3 ≤ m ≤ V−2.**
  - m+1 ∈ [4, V−1] and m−2 ∈ [1, V−4], so both factors sin((m+1)x₀) and sin((m−2)x₀) are positive. sin 2γ > 0 because γ < π/2; this is where γ < π/2 is used.
  - **N = V, e = O.** O ∈ [1, V−1] always.
  - **N = n, X = 2x₀, e = E/2, with the same q.** This needs q ≤ n−1, i.e. ρ ≤ n/2. E is even and lies in [1, V−1], so E ∈ [2, V−2] and E/2 ∈ [1, n−1] always. The left side is |sin(Eγ)|/sin 2γ and the right side is sin(Ex₀)/sin 2x₀.
  - **Product.** If a ≤ A and b ≤ B with a, b ≥ 0 and A, B > 0, then ab = AB only if a = A and b = B. If a factor is 0, the right side is 0 < LHS. So Φ = 0 needs equality in both inequalities.
  - That needs O ∈ {1, V−1} (q ∉ {1, V−1}) and q = n−1. The alternative, E ∈ {2, V−2}, happens only at V = 6.
  - So the only candidates are m = 3 and m = V−2 with ρ = n/2 (V = 4k). Writing γ = π/2 − x₀:
    - m = 3: sin 4γ·sin γ = −sin 4x₀·sin γ < 0.
    - m = V−2: sin((V−1)γ) = cos x₀ > 0 and sin((V−4)γ) = −sin 4x₀ < 0.
  - In both cases the right side is negative and Φ > 0.
- **D₁₂(m) = D₀₁(m−1) > 0 for 3 ≤ m ≤ V−1.**

### 3.5 Step 5 (PROVED; matches the claim)

- **Common point ⇔ relation.** −e_m = cone(−p_m, −p_{m+1}) ∩ S³ and Δ₁ = cone(p₀, p₁, p₂) ∩ S³. A common point is exactly a relation a·p_m + b·p_{m+1} + Σyᵢpᵢ = 0 with all coefficients ≥ 0 and (a, b) ≠ 0. (a·p_m + b·p_{m+1} ≠ 0, because consecutive vertices are not antipodal.)
- **First determinant.** det[relation, p₀, p_m, p_{m+1}] = 0 gives −2·(y₁D₀₁ + y₂D₀₂) = 0, since det[p₁, p₀, …] = −2D₀₁ and det[p₂, p₀, …] = −2D₀₂. So y₁ and y₂ enter with the same sign.
- **Second determinant.** det[relation, p₂, p_m, p_{m+1}] = 0 gives +2·(y₀D₀₂ + y₁D₁₂) = 0 (det[p₀, p₂, …] = 2D₀₂ and det[p₁, p₂, …] = 2D₁₂, with no transposition), again with the same sign.
- In both identities the factor 2 is for unit-modulus coordinates. With the 1/√2 normalisation it is ½; only its sign matters.
- **Ranges.** For 3 ≤ m ≤ V−2 the needed ranges are D₀₁: m ∈ [3, V−2], D₀₂: [3, V−2], D₁₂: [3, V−2]. All are contained in the proved ranges, and the indices 0 < 1 < 2 < m < m+1 ≤ V−1 are ordered (not needed anyway, since the formula holds for all t).
- **The four remaining values of m.**
  - m = V−1: the vectors {p₋₁, p₀, p₁, p₂}, with coefficients (a, b + y₀, y₁, y₂).
  - m = 0: {p₀, p₁, p₂}, with (a + y₀, b + y₁, y₂).
  - m = 1: {p₀, p₁, p₂}, with (y₀, a + y₁, b + y₂).
  - m = 2: {p₀, p₁, p₂, p₃}, with (y₀, y₁, a + y₂, b).
  - Independence (D(0, 1, 2, 3) = D₀₁(2) > 0, and the shift) forces every merged coefficient to 0. Merged coefficients are sums of nonnegative terms, so a = b = 0.
- **Shift symmetry.** g = diag(e^{2πi(ρ−1)/V}, e^{2πiρ/V}) is linear, commutes with A, and maps p_t ↦ p_{t+1} and Δ_j ↦ Δ_{j+1}. The m-cases cover all V edges of AP.
- **Step 1.**
  - ∂Δ_j = e_{j−1} + e_j − f_j.
  - Σ_{j odd}(e_{j−1} + e_j) = P, and Σ_{j odd} f_j joins the even vertices in increasing order, which is H. So P − H = ∂Σ_{j odd}Δ_j, and P − Q = ∂Σ_{j even}Δ_j. This needs V even.
  - So lk(AP, P) − lk(AP, H) = I(AP, Σ_{j odd}Δ_j) = 0. P and H lie in the union of the triangles, so all the linking numbers are defined.
  - −I has determinant +1 and preserves S³, hence its orientation. So lk(P, AH) = lk(AP, H).
  - x = ρ(ρ−1) is Theorem A with r = ρ−1, which is in range (1 ≤ ρ−1 < n−1). The value is positive in the stated orientation (lk code).

### 3.6 Consequences

- **Transfer.** (−1)^j·C_{r,r+1}(θ_j) = C_{−ρ,−(ρ−1)}(θ_j) with ρ = n − r. So Γ\* = conj·swap P(V; ρ−1, ρ) with the vertex labels preserved, hence the halves too. Both maps preserve orientation and commute with A. Range: n/2 ≤ r ≤ n−2 ⇔ 2 ≤ ρ ≤ n/2.
- **Perturbation stability at fixed V.** The disjointness statements needed are:
  - P ∩ AP = ∅ for x (Theorem A);
  - Γ\* ∩ A(H\* ∪ Q\*) = ∅ for x₂(Γ\*) (B⁺, transferred);
  - Γ\* ∩ AΓ\* = ∅ for x(Γ\*) and S (Theorem A for P(V; ρ, ρ−1)).

  All are proved. A small perturbation keeps compact disjoint sets disjoint, and the twist of a perturbation is a perturbation of the twist.
- **(J_α).** x + α·x₂(Γ\*) − V²/4 = k² + k + 2α(k² − k) − 4k² = (2α−3)k² − (2α−1)k. This is > 0 iff k > (2α−1)/(2α−3). A generic perturbation keeps the values, and note 5.3 says one generic polygon above V²/4 refutes (J_α). At α = 3/2 the value is −2k, so this family gives exactly the threshold 3/2.
- **x₂(M_8) = 4.** M_8 = P(8; 1, 2) is ρ = 2 = n/2, n = 4.
- **S = 0.** S(Γ\*) = 2ρ(ρ−1) − 2ρ(ρ−1) = 0. Γ\* ∩ AΔ_j = ∅ ⇔ AΓ\* ∩ Δ_j = ∅, which persists under small perturbation, so each I(Γ₁, AΔ_j) = 0.
- **What changes in the published note if adopted.**
  - 4.6: x₂ at V = 8 becomes proved.
  - 4.12 Limits, and §7 lines on x₂(Γ\*) and (J_α): superseded.
  - 5.4 becomes: false for α > 3/2, open on (0, 3/2].
  - 6.7 item 2: becomes a theorem.
  - §7 "x ≤ rs … not claimed" and §8 item 1: replaced by Theorem C and B⁺.
  - Brief 3a "Do not use as proved: the Γ_k formulas; disjointness of exact Γ_k": superseded.

## 4. Computations (all in `/home/claude/review93/ref/`)

| File | What | Arithmetic | Result |
|---|---|---|---|
| `detformula.py`, `detratio.py`, `detexact.py` | det[p_{t₁..t₄}] against D; D₀₁, D₀₂ = 2Φ, D₁₂ | sympy exact (exp-rewrite simplification); 40-digit spot checks | Unnormalised det − 2D ≡ 0 and normalised det − D/2 ≡ 0 exactly. The literal "normalised det = 2D" is false (residual up to 2.8). The special cases have residual < 10⁻⁴⁰ (40 digits) at 2000 random real points |
| `diaglemma.py`, `diaglemma300.log` | Diagonal Lemma, all (N, e, q) | mpmath.iv, 30 digits, N = 2..300 (8,955,050 cases); float64 N ≤ 500 | 0 failures. Equality cases certified as equalities. Smallest certified strict margin 3.29·10⁻⁴ (300, 2, 2); float 1.18·10⁻⁴ at N = 500 |
| `kernel_test.py`, `kernel_test120.log` | Independent B⁺ certificate: kernel of [p_m, p_{m+1}, p₀, p₁, p₂] has components of strictly opposite sign (3 ≤ m ≤ V−2); 4 consecutive vertices independent; signs of the three minors | mpmath.iv from coordinates (no D formula) | Even V = 8..120, 841 (V, ρ): 0 failures. All minors > 0; smallest lower bounds D₀₁, D₁₂ ≥ 1.8·10⁻⁷ and D₀₂ ≥ 7.4·10⁻⁷ at V = 120, ρ = 2 |
| `x2_lk.py` | x, lk(P, AH), lk(P, AQ) of P(V; ρ−1, ρ); lk of the twist of P(V; n−ρ, n−ρ+1) with its halves; x of the adjacent screw | certified-float lk (batches 90–91) | Even V = 8..80, 361 cases: all equal ρ(ρ−1) (and (n−ρ)(n−ρ+1)); 0 Deg, 0 mismatch |
| `lemmaTprime_test.py`, `.log` | Lemma T′ on 19 non-screw curve pairs | certified-float lk; **float** crossing count | 19/19 agree with ad − N_below = bc + N_above |
| `slope_rational.py`, `slope_identity.py` | slope = M·e^{2ρ}; monotonicity of ρ | sympy exact (rational form) | Identity exact; derivative sign sin((φ₁−φ₂)/2)·sin((φ₁+φ₂)/2) |
| `thmC_D.py` | D on all disjoint screws of `b91scan.json` | **float** (C¹ lifted graph, grid 6000 per edge + bisection) | rs − x = D and #above = D on 1948/1948; x ≤ rs everywhere |
| `thmC_slope.log` | Sign and slope identity at every root, V ≤ 30 | **float** | 684 roots, 0 failures (296 at vertices) |
| `misc_checks.log`, `vertex_exceptions.log` | xneg = −x; the "all double points at vertices" remark for (V; r, r+2), r and V odd | integers from the scan; **float** | xneg = −x on 1948/1948. The remark fails (float) on (31; 13, 15), (35; 15, 17), (39; 17, 19) |

## 5. Unfinished / not checked

- The prover's tabulation ("1260 cases") and its float checks were not re-run.
- The vertex remark for s = r + 2: the 3 apparent exceptions are a float result, not certified.
- The 8 crossing cases: transversality and the count 4V. The cancellation follows from B⁺ and T′ only given transversality.
- Theorem C has float tests only. The proof is general.
- B⁺ certificates are finite (V ≤ 120 intervals, V ≤ 80 lk). The proof is general.
- The certified lk code was not re-certified.
- B⁺ was tested on Δ₁ only, with the other triangles by the (trivial) shift symmetry. There was no direct test on every Δ_j.

## 6. Do not build on

- Remark 1 of Theorem C as written ("V even, both odd ⇒ P = AP"). Use instead: P = AP iff v₂(V) > v₂(g).
- The literal normalisation "det[p_{t₁}, …, p_{t₄}] = 2D" with the brief's 1/√2. It is D/2 there, 2D for unit-modulus coordinates. The sign is unaffected.
- "Every double point at a vertex for s = r+2 with r, V odd", until it is checked exactly.
- Lemma T′ applied literally to "C¹ curves". Use the piecewise-C¹ / transverse-projection hypothesis.
