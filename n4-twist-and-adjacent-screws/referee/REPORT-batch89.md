# Batch 89 cold review: composite chain, mirror step, (Q1)/(Q2) split, (J_α)

> **Erratum (follow-up, same day):** the statement below that (J_α) survives for α ≤ 2 is superseded.
> screw(16; 4, 5) has x = 20 and x₂(Γ*) = 24, so x + 2x₂* = 68 > 64 = V²/4 (exact, generic).
> The family screw(4k; k, k+1) refutes (J_α) for α > 1.6111 rigorously, and for every α > 3/2 if its pattern holds for all k.
> P has the invariants of screw(12; 3, 4) (k = 3). See REPORT-batch89-P-table.md.

Referee: cold. Every number below comes from my own exact-integer code in `rev/`, written fresh from a45/README §1–3. I did not
import prev/rev88; my numbers agree with its batch-88 table on all 29 polygons. Nothing outside /home/claude/review89 was modified.

## Conventions

- Labels p_1..p_V follow the stored order. Γ* negates the odd labels, with no re-orientation. H = Γ_ev, Q = Γ_od.
- lk(K, L) = I(K, cone_c(L)). The sign at a crossing of arc q0→q1 with cone(a,b,c) is sg det(a,b,c,q1).
- Calibration: the Hopf link (xy-circle, zw-circle) gives +1. lk was symmetric and independent of c on 200 random pairs, and
  lk(K, −K) was independent of c on 150 random K.
- Two non-transversal cases arise in lk(Γ, −Γ) and lk(Γ, −H) by construction, and are handled exactly:
  - e_i lies in the hyperplane of cone(c, −p_i, −p_{i+1}) but is disjoint from that triangle;
  - endpoint touches, where the vertex lies outside the closed triangle.
  Any other degeneracy raises an error. None occurred on the polygons reported.
- Fast path for the search: `rev/fastlk.c` uses int128 and needs |coord| ≤ 4096. It agrees with the Python code on 300/300 random
  polygons for (x, x₂, x*, x₂*, σ), and on all 40 search optima.
- Mirror: R = diag(−1, 1, 1, 1).

## Verdicts

| Claim | Verdict |
|---|---|
| H1 | **PROVED**: exact, no O(V) loss, V even |
| H2 | **PROVED**: no sign hypothesis on x; V/2 is correct |
| H3 | **PROVED** |
| H4 | **PROVED** (algebra), with the scope stated below |
| H5 | **PROVED** as a sufficient condition (precise form below); strictly stronger than needed |
| H6 | **PROVED** as arithmetic about this route; it does not show that (Q2) is useless in principle |
| H7 | **PROVED** |
| H8 | **PROVED** (algebra, orientation, cabling). Correction: (J_α) is **FALSE for every α > 2** |
| H9 | **CONFIRMED** (own code; all numbers reproduced) |
| H10 | **No counterexample** for α = 1, ½, ¼ at V = 8–14. Best values are well below V²/4. The screws attain the maximum in every case found, but not uniquely |

## H1

Definitions (a45 §1):
- μ_j = min(A_j, B_j), counted over the V − 4 edges of Γ that are not adjacent to P_j.
- β_j = the number of edges of the half containing f_j that cross P_j strictly. That half consists of the f_k with k ≡ j (mod 2).
  The edges f_{j−2}, f_j, f_{j+2} have an endpoint on P_j and are not counted.

**β_j ≤ μ_j.**
- f_k crosses P_j iff exactly one of e_{k−1}, e_k does. Reason: the closed triangle boundary e_{k−1} + e_k − f_k meets the great
  sphere an even number of times, each short arc crosses at most once, and no endpoint lies on P_j.
- For k ≡ j (mod 2) the pairs {e_{k−1}, e_k} are disjoint.
- For k ∉ {j, j±2}, both edges of the pair are non-adjacent to P_j.
- So each strictly crossing f_k uses one A-edge and one B-edge from disjoint pairs, giving β_j ≤ min(A_j, B_j).

**μ_j ≤ B_j** is trivial. Hence ½Σβ_j ≤ ½Σμ_j ≤ ½ΣB_j = b exactly, with no O(V) term.

Caveat: this is for V even. For V odd β_j is defined through Γ⁽²⁾, and only β_j ≤ 2μ_j holds (Lemma 45.3(b)).

**Checked:** β_j ≤ μ_j ≤ B_j for every j on 29 data polygons, 350 random polygons (V = 6..16, including 100 torus-type), and all
40 search optima.

## H2

Each step holds for every generic Γ with V even, with no sign assumption:
1. 2x − x₂ ≤ |x₂ − 2x| ≤ a (Prop. 45.1 is an absolute-value bound; the "x ≥ 0" in its "hence" is not needed).
2. x₂ − x₂* = λ with |λ| ≤ Σ⌈β_j/2⌉ ≤ ½Σβ_j + V/2 (batch 88, G3/G5).
3. ½Σβ_j ≤ b (H1).
4. a + b ≤ V²/2. This bound is exact:
   - a perturbed Γ₁ meets P_j in at most A_j + 4 points: the A_j robust crossings, at most one each for the perturbed
     e_{j−2}, e_{j−1}, e_j, e_{j+1}, and none for the B-edges;
   - so a + b ≤ ½Σ(A_j + B_j + 4) = V²/2.

Hence 2x ≤ V²/2 + V/2 + x₂(Γ*).

The constant V/2 is right. It comes only from ⌈β/2⌉ ≤ β/2 + ½, so it can be refined to ½·#{j : β_j odd}.

**Checked:** on all 29 + 350 + 40 polygons. The minimum margin was 17 on random polygons, 45 on the data, and 49 on screw14.

## H3

- R is linear with det R = −1, so lk(RK, RL) = −lk(K, L).
- R commutes with −I, with taking halves, and with the twist (negating selected vertices). So (RΓ)* = R(Γ*).
- Hence x, x₂ and x₂(Γ*) all change sign.
- P_j(RΓ) = R·P_j, and crossings are preserved, so A_j, B_j, β_j, b and a are unchanged.
- H2 for RΓ gives x₂* − 2x ≤ V²/2 + V/2.
- The exchanged form is H2 for Γ*, which is generic (G1) with Γ** = Γ.

Orientation trap: reversing the traversal of Γ is *not* a mirror. It leaves lk unchanged, and with V even it swaps the label parity
(Γ* becomes AΓ* reversed). Only a reflection gives the sign changes.

**Checked:**
- twist∘mirror = mirror∘twist (as lists), the sign changes of x, x₂, x₂*, and the invariance of A, B, β: on 29 + 350 + 40 polygons;
- |2x − x₂*| ≤ V²/2 + V/2 and |2x* − x₂| ≤ V²/2 + V/2: on all of them.

## H4

From H2 with deg = x/2: deg ≤ V²/8 + V/8 + x₂(Γ*)/4 for every generic Γ with V even.

Scope:
- This is an upper bound on deg, not on |deg|. For x < 0 use H3, which needs x₂* ≥ −o(V²); or mirror first, so the family must be
  taken in the orientation x ≥ 0.
- "1/8 along any family with x₂* ≤ o(V²)" is correct for those families. It gives κ = 1/8 only if the family contains
  near-maximisers of x for each even V.
- Odd V reduces to even V: inserting a vertex near the midpoint of an edge and perturbing does not change x, so x_max(V) ≤ x_max(V+1).

## H5

- x₂(Γ*) = σ(Γ*) + m∥(Γ*) by (S1) for Γ*, and σ(Γ*) = σ(Γ) by G2. **Checked** exactly on all polygons.
- Correct sufficient condition: there are ε > 0 and a function δ(V) = o(V²) such that every generic Γ with V even and
  x ≥ (¼ − ε)V² has σ ≤ δ(V) (Q1) and m∥(Γ*) ≤ δ(V) (Q2).
- Then for those Γ, 2x ≤ V²/2 + V/2 + 2δ(V), so x ≤ V²/4 + o(V²). The remaining Γ have x < V²/4 anyway. So κ ≤ 1/8.
- The o(V²) must be uniform over Γ at each V. With ε → 0 the condition stays sufficient as long as the threshold stays at most
  (¼ + η)V² for every η > 0.
- The minimal form is a single condition: for every η > 0, eventually x ≥ (¼ + η)V² ⇒ σ + m∥(Γ*) < 2ηV² − V/2.
- (Q1) and (Q2) are each strictly stronger than what is needed. Only upper bounds on σ and m∥* are used. Each could fail while
  1/8 holds.
- (Q1) is not vacuous: the screws have x = (V/2 − 1)(V/2 − 2) ≥ (¼ − ε)V² for large V.

## H6

- The halves are generic V/2-gons, so σ ≤ 2c(V/2)² + O(V) = cV²/2.
- With (Q2), H2 gives x ≤ V²/4 + cV²/4 + o(V²). So c_even ≤ ¼ + c/4, and the self-consistent value is c ≤ 1/3 in x/V² units.
- 1/3 > 2·0.1352884 = 0.27058, and (497 − 5√265)/3072 = 0.1352884 checks.
- Inserting the published c₀ = 0.27058 gives 0.3176, which is worse than c₀.
- Using Theorem 45.6 (|σ| ≤ Σμ + 3V) instead of the crude bound reproduces x₂ ≤ 3b, which is the 23/168 route and also gives no gain.
- So "(Q2) alone is not enough" is correct for these combinations. It is not a proof that (Q2) cannot combine with other
  constraints, for example the Addendum-46 inequality |x₂| ≤ 2b + 6b²/V²; I did not check those.

## H7

a ≥ 2x − x₂ and a + b ≤ V²/2 give b ≤ V²/2 − 2x + x₂. For x ≥ (¼ − ε)V² this gives b ≤ 2εV² + x₂. Exact.

Note that this is x₂(Γ), not x₂(Γ*).

**Checked** b + |2x − x₂| ≤ V²/2 on all polygons.

## H8

**Algebra.** H3 gives x₂* ≥ 2x − V²/2 − V/2. Then x + α(2x − V²/2 − V/2) ≤ V²/4 + o, so (1 + 2α)x ≤ (1 + 2α)V²/4 + o(V²). Correct for
any α > 0. Only (J_α) on polygons with x ≥ 0 is used.

**Orientation.**
- The inequality for one fixed Γ is not mirror-invariant, but "for all Γ" quantifies over a mirror-closed class. So (J_α) as
  stated is equivalent to the two-sided form |x + α·x₂(Γ*)| ≤ V²/4 + o(V²) for all Γ.
- The weaker form (J_α⁺), "for all Γ with x ≥ 0", already suffices for the reduction.
- Whoever runs the tests must say which form is tested. Maximising the signed quantity from x ≥ 0 starts tests neither form
  exhaustively. I maximised the two-sided form, over Γ and Γ*.

**Monotonicity (new, proved).** If (J_α) holds, then (J_α′) holds for every 0 ≤ α′ ≤ α. Reason: x + α′x₂* is the convex combination
(1 − t)·x + t·(x + αx₂*) with t = α′/α, and x ≤ V²/4 + o by the reduction. So α = 1 is the hardest of the three tested values, and
(J_0) is the target itself.

**Cabling.**
- For V even, label parity is constant along the strands. So (Γ_m)* = (Γ*)_m, and the halves of Γ_m are the cables of the halves.
  For thin tubes, x, x₂, x* and x₂* are all multiplied by m² exactly (homology in disjoint tubular neighbourhoods).
- **Checked** exactly on screw14, F14_0.7, F18_0.7, sig14 and S14_1.0 (m = 2), and F14_0.5 (m = 3). Twist∘cable = cable∘twist held.
- So (x + αx₂*)/V² is exactly cable-invariant. Hence **one finite polygon with ratio > ¼ refutes (J_α) asymptotically.**

**Refutation of (J_α) for α > 2.** The V = 12 polygon P below, found in my H10 search, has x(P) = 12 and x₂(P*) = 12:

```
P = [(-88,-1990,1746,-3466),(3459,1911,-829,166),(-2644,2155,-3996,1035),(-2827,-2363,3321,1218),
     (3786,-2078,2712,-858),(223,3035,-3733,-3463),(-2384,819,2437,2163),(3193,-3786,-221,3633),
     (-104,-2074,-2286,-2683),(785,2159,1963,-3452),(2124,3610,216,3935),(-2415,-2746,-1732,1675)]
```

- All 495 minors are nonzero; σ = 4, b = 18, x₂(P) = −12, x(P*) = 6.
- Its ratio (12 + 12α)/144 exceeds ¼ iff α > 2.
- Cables P_2 (V = 24: x = x₂* = 48) and P_3 (V = 36: x = x₂* = 108) were checked generic and exact, with the same ratio.
- So **(J_α) is false for every α > 2.**
- At α = 2, P attains exactly V²/4 = 36. That is equality in the exact form, not a violation.
- A V = 14 polygon with x = x₂* = 16 (rev/runs/x_alpha2_14.txt, twisted) gives 48 < 49 at α = 2.
- The surviving range is α ≤ 2 at best; the user's α ∈ {1, ½, ¼} are untouched.

## H9 (own numbers; data/ has 29 polygons)

All checks pass on all 29: H1, P45.1, (S1) for both Γ and Γ*, σ* = σ, the λ bound, H2, H3 both ways, H5, H7, and the mirror checks.

Margins:
- H2: 45–228;
- H3: 45–228;
- exchanged H3: 89–276.

Screws, stored and freshly built (r, s) = (V/2 − 1, V/2 − 2) with small noise:

| V | x | x₂ | x* | x₂* | σ | b | Σβ | m∥ | m∥* |
|---|---|---|---|---|---|---|---|---|---|
| 14 | 30 | −10 | 2 | 4 | 4 | 7 | 14 | −14 | 0 |
| 18 | 56 | −14 | 2 | 4 | 4 | 9 | 18 | −18 | 0 |
| 24 | 110 | −20 | 2 | 4 | 4 | 12 | 24 | −24 | 0 |

Screw20 has x = 72 and the same pattern. All claimed numbers are confirmed. As in batch 88, x* = 2 is numerical only.

Random polygons: 350 (V = 6..16), with 0 failures of any check.

## H10 (own search)

**Method.**
- Simulated annealing with exact objective max(|x + αx₂*|, |x* + αx₂|): this is (J_α) for Γ and for Γ*, in both orientations.
- Integer coordinates are in [−4000, 4000]. All 4×4 minors involving a moved vertex are required to be nonzero.
- Starts:
  - random;
  - random torus polygons screw(V; a, b);
  - the screw (V/2 − 1, V/2 − 2).
- Runs: V = 8, 10, 12, 14 × α = 1, ½, ¼ × 3 starts, 20 s each; two 90 s runs at α = 1; two 40 s runs at α = 2.
- Compute: about 8 min wall on 2 cores (about 16 core-min), and 0.17–0.6 M evaluations per run.
- Every optimum was re-verified in the independent Python code, including all minors.

Best value of max(x + αx₂*, −x − αx₂*), against V²/4:

| V | V²/4 | α = ¼ | α = ½ | α = 1 | screw + 4α | best ratio at α = 1 |
|---|---|---|---|---|---|---|
| 8 | 16 | 7 | 8 | 10 | 7 / 8 / 10 | 0.156 |
| 10 | 25 | 13 | 14 | 16 | 13 / 14 / 16 | 0.160 |
| 12 | 36 | 21 | 22 | 24 | 21 / 22 / 24 | 0.167 |
| 14 | 49 | 31 | 32 | 34 | 31 / 32 / 34 | 0.174 |

- **No counterexample to (J_α) for α ≤ 1.** The largest ratio found is 0.1735, the screw at V = 14 with α = 1. On the data,
  screw24 gives 114/576 = 0.198 at α = 1.
- The screw value x + 4α was never beaten. At V = 12 and α = 1 it is tied by P (12 + 12 = 24), so the screw is not the unique
  maximiser.
- The plus-form maximum, max over Γ of sgn(x)(x + αx₂*), equalled the two-sided maximum in every run.
- Limits: small V, short runs, coordinates bounded by 4096. This is not evidence about the asymptotic margin, and V ≤ 14 says little
  about whether α = 1 survives at large V. The relevant warning is P: polygons with x₂* ≈ x at x ≈ V²/12 exist.

## Do not build on

- (J_α) for any α > 2: refuted, by P and its cables. α = 2 is tight at V = 12 in the exact form, so do not propose α = 2 either.
- (J_α) as stated without the two-sided or x ≥ 0 qualifier. State |x + αx₂*| ≤ V²/4 + o(V²), or (J_α⁺) for x ≥ 0, and test the
  form you state.
- "The screw is the maximiser of x + αx₂*": false as a uniqueness claim (P ties at V = 12, α = 1). It is only the best found for
  α ≤ 1 at V ≤ 14.
- H6 read as "(Q2) cannot help": it shows only that (Q2) plus the crude σ bound, or plus Theorem 45.6, gives nothing.
- Any version of H1 or H2 for V odd: β is defined differently there, and β_j ≤ 2μ_j only.
- "x(Γ*) = 2 on screws" as a theorem: numerical only.
- Reading H4 as a bound on |deg| without the orientation or sign condition on x₂*.

## Safe to build on

- H1 (exact), H2 (no sign hypothesis), H3 (two-sided and exchanged), H4 (orientation x ≥ 0), H5 (with the quantifiers above),
  and H7.
- The (J_α) reduction for 0 < α ≤ 2, monotonicity in α, and exact cable invariance of (x + αx₂*)/V².

## Files (rev/)

- core89.py: exact primitives and quantities.
- evalq.py: all checks per polygon, plus data_eval.log and data_results.json.
- random_checks.py (+ .log).
- cable89.py (+ .log) and cableP.py (+ .log).
- fastlk.c and fast.py: C exact lk and its wrapper.
- search.c: annealing; runs/ holds the outputs.
- verify_runs.py (+ .log): Python re-verification of the optima.
