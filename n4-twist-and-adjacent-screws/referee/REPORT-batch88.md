# Batch 88 cold review: twist duality and G5

Referee: cold, no prior context. All numbers come from my own exact-integer code in `rev/`. That code is written from the definitions in a45/README §1–3: integer vectors in R⁴ stand for points of S³, an edge [u,w] is the short arc cone(u,w), and no float enters any decision. p605/zlib.py was used only as a cross-check. Nothing under a45/, data/ or p605/ was modified.

**Data scope (coordinator correction):** data/ holds 29 polygons, not 39 (11 F runs, 14 σ-large = S×6, L×5, sig×3, and 4 screws). G7 was recomputed on those 29.

**Conventions:**
- Vertices are labelled p_1..p_V in stored order (stored G[0] = p_1).
- Γ* flips the odd labels (s_i = (−1)^i), with no re-orientation.
- H = Γ_ev = (p_2, p_4, …) and Q = Γ_od.
- lk(K, L) := I(K, cone_c(L)), with I(arc q0→q1, triangle cone(a,b,c)) = sg det(a,b,c,q1) at a transversal interior crossing. This is derived from sg det(P, q̇, ṫ₁, ṫ₂).
- Calibration: this gives lk = +1 on the standard Hopf link. lk was symmetric and independent of the cone point on 200 random pairs.
- Flipping the even labels instead gives AΓ*. Every number reported (x, x₂, A_j, B_j) agreed on all 29 polygons; lk(AX, AY) = lk(X, Y) because det(−I₄) = +1.

## Verdicts

| Claim | Verdict |
|---|---|
| G1 | **PROVED** (verified) |
| G2 | **PROVED** (verified) |
| G3 | **PROVED** (verified, incl. chain identities vs test curves and negative controls) |
| G4 | **PROVED** (trivial algebra plus Prop 45.1; verified) |
| G5 | **PROVED**, with comments: sharper form available; not stronger than the known σ ≤ 0 criterion, but incomparable with it |
| G6 | algebra and A_j(Γ*) ≤ 1 **PROVED**; x(Γ*) = 2 **CONFIRMED numerically only** (V = 8..30) |
| G7 | **CONFIRMED** on the 29 available polygons; all counts match the coordinator's restricted figures |
| G8 | no counterexample. Best x₂ − b − V/2 with x ≥ 1, x₂* ≥ 1 is −7 (V = 8), −8 (V = 10), −13 (V = 12), and −12 from data starts |

## G1: same spheres, A/B swap, genericity

D*_j(y) = det(s_{j−1}p_{j−1}, s_jp_j, s_{j+1}p_{j+1}, y) = s_{j−1}s_js_{j+1}·D_j(y). So P_j(Γ*) = P_j(Γ). For a non-adjacent edge,

D*_j(s_ip_i)·D*_j(s_{i+1}p_{i+1}) = s_is_{i+1}·D_j(p_i)D_j(p_{i+1}) = −D_j(p_i)D_j(p_{i+1}),

because s_is_{i+1} = −1 (this needs V even so that the parity alternates across the edge e_V = [p_V, p_1]). A short arc crosses {D = 0} iff its endpoint values have opposite signs. Hence A_j* = B_j and B_j* = A_j, μ_j is unchanged, and b(Γ) = ½ΣA_j(Γ*). The adjacent edges e_{j−2}, …, e_{j+1} have an endpoint on P_j in both polygons and are excluded in both, so nothing changes there.

Genericity:
- Every 4×4 minor of Γ* is ± the corresponding minor of Γ, so all are nonzero.
- Edges are short arcs by definition (the cone of two independent vectors).
- Γ* ∩ AΓ* = ∅:
  - Non-adjacent edge pairs would need a vanishing minor.
  - For adjacent pairs, span(p_i, p_{i+1}) ∩ span(p_{i+1}, p_{i+2}) is the line of p_{i+1}, and e*_i, −e*_{i+1} contain the opposite rays ±s_{i+1}p_{i+1}.
  - An arc is disjoint from its own antipode.

Numerically: the swap was exact and μ, β were equal on 29/29 data polygons and 400/400 random ones. No degeneracy was raised in any lk of Γ*.

## G2: halves

For j odd, f*_j = [p_{j−1}, p_{j+1}] = f_j (both labels even). For j even, f*_j = [−p_{j−1}, −p_{j+1}] = Af_j, with the same direction. So Γ*⁽²⁾ = H + AQ as oriented chains (checked vertex by vertex: halves_ok 29/29).

The other parts were verified on 29 data and 400 random polygons:
- x(AQ) = lk(AQ, Q) = x(Q);
- σ(Γ*) = σ(Γ);
- lk(H_*, −Q_*) = lk(H, Q).

## G3: lune formula

Write L_j = Δ_j − Δ′_j, with Δ_j = cone(p_{j−1}, p_j, p_{j+1}) and Δ′_j = cone(p_{j−1}, −p_j, p_{j+1}). Then

∂L_j = e_{j−1} + e_j − [p_{j−1}, −p_j] − [−p_j, p_{j+1}],

since the two f_j terms cancel.
- For j odd, the subtracted pair is (e*_{j−1}, e*_j) of Γ*.
- For j even, it is the corresponding edges of AΓ*, which flips the even labels.
- The pairs {e_{j−1}, e_j} over one parity of j partition the edges. So Γ − Γ* = Σ_{j odd}∂L_j and Γ − AΓ* = Σ_{j even}∂L_j. The parities and the placement of Γ* vs AΓ* are as stated.

**Region of multiplicity one.** In the basis (p_{j−1}, p_j, p_{j+1}), Δ_j has p_j-coefficient > 0 and Δ′_j has it < 0, so their interiors are disjoint. The union is {α p_{j−1} + t p_j + γ p_{j+1} : α, γ ≥ 0}, the lune between the half-circles p_j → p_{j∓1} → −p_j. The orientations agree: sg det(a,b,c,n) = −sg det(a,−b,c,n), checked for every j in 400 random polygons. The choice of lune versus its complement changes L_j by [P_j], and a closed curve meets [P_j] with signed count 0, so it is irrelevant.

**Linking.**
- With AH: lk(Γ, AH) = lk(Γ*, AH) + Σ_{j odd} I(AH, L_j).
- With AQ: lk(Γ, AQ) = lk(AΓ*, AQ) + Σ_{j even} I(AQ, L_j), and lk(AΓ*, AQ) = lk(Γ*, Q).
- Since x₂(Γ*) = lk(Γ*, AH) + lk(Γ*, A(AQ)), this gives x₂(Γ) = x₂(Γ*) + λ, with K_j = H for j odd and Q for j even. These are the halves containing f_j.
- λ = m∥(Γ) − m∥(Γ*) also holds term by term: L_j = Δ_j − Δ′_j, Δ′_j = Δ*_j, and K_j is the matching half of Γ*.

**Position of AK_j relative to L_j.**
- AK_j meets P_j in its β_j strict crossings (A preserves P_j), the in-plane run −f_j, and the touches at −p_{j±1}.
- −p_{j±1} has coordinate −1 on p_{j±1}, so it lies outside the closed L_j.
- −f_j has α, γ < 0 throughout, so it is disjoint from L_j. ±p_j are not on AK_j because p_j ∉ K_j.
- So every intersection with L_j is a transversal strict crossing.

**Alternation.** Along the closed curve AK_j, the crossing events with P_j (the strict crossings, plus the in-plane run when it crosses) alternate in sign. A subset sum is therefore at most half the number of events, so |λ_j| ≤ ⌈β_j/2⌉ and |λ| ≤ ½Σβ_j + V/2. The bound is applied to AK_j, the correct curve, which has the same β_j as K_j.

**Checks (exact).**
- Chain identities: lk(T, Γ) − lk(T, Γ*) = Σ_{odd} I(T, L_j) and lk(T, Γ) − lk(T, AΓ*) = Σ_{even} I(T, L_j). Tested against 1200 random test polygons T (3 per polygon, 400 random Γ with V = 6..16, same cone point): 0 failures.
- Negative control 1: pairing the even lunes with Γ* fails in 33/60 cases.
- Negative control 2: using the wrong half for K_j runs into a degeneracy, because the wrong half passes through the lune corner −p_j.
- x₂ = x₂* + λ, λ = m∥ − m∥*, (S1) for both polygons, the per-sphere bound 2|λ_j| ≤ β_j + 1, and a direct count (crossing points landing in {α, γ > 0}) equal to the two-triangle count all held on 29/29 data polygons and 400/400 random ones.
- On random polygons max(2|λ| − Σβ − V) = −6. The bound is attained exactly on the screws (λ = −V, ½Σβ = V/2).

## G4

E ≥ −2V and E ≤ ΣA + 2V follow from |x₂ − 2x| ≤ a ≤ ½ΣA + 2V, which is orientation-free. The identity

x₂ − b = x₂* + λ − ½ΣA* = 2x* + λ − E*

is pure algebra. Both held exactly on 29 data and 400 random polygons.

## G5

The three-line proof is correct: x₂ = x₂* + λ ≤ x₂* + ½Σβ + V/2, and β_j ≤ μ_j ≤ B_j. The symmetric form holds because β and μ are twist-invariant. It held on 29 data and 400 random polygons in both directions.

Comments:
- The max(·, 0) only weakens it. The sharp statement is x₂ ≤ x₂(Γ*) + ½Σβ_j + V/2, so (T) holds whenever x₂(Γ*) ≤ b − ½Σβ_j, which can be positive. Example: sig14 has x₂* = 3 > 0 yet G5's bound is 31.5 ≤ b + V/2 = 40.
- **Comparison with known results.** (S1) + Lemma 45.3(c) (whose proof gives Σ⌈β_j/2⌉) already give x₂ ≤ σ + ½Σβ + V/2. So "σ ≤ 0 ⇒ (T)" was already known, with no hemisphere hypothesis. G5 replaces σ by σ + m∥(Γ*). That is better iff m∥(Γ*) < 0 and worse iff m∥(Γ*) > 0, so the two are incomparable. What is proved is (T) whenever σ + min(0, m∥(Γ*)) ≤ 0, the union of the two criteria.
- So "extends Theorem E from σ = 0 to σ + m∥(Γ*) ≤ 0" is inaccurate: G5 does not contain the σ ≤ 0 case. F18_0.5 has σ = 0 and x₂* = 2; the old criterion covers it and G5 does not.
- **The new content** is the joint bound |m∥(Γ) − m∥(Γ*)| ≤ ½Σβ + V/2 (one alternation per sphere on the lune Δ_j ∪ Δ*_j). The separate Lemma 45.3 bounds give only Σβ + V for that difference.
- **Coverage on the data:**

| Group | σ ≤ 0 | x₂* ≤ 0 | either |
|---|---|---|---|
| F | 9/11 | 8/11 | 9/11 |
| σ-large | 0/14 | 13/14 | 13/14 |
| screws | 0/4 | 0/4 | 0/4 |

  With the sharp β-forms of both bounds, 23/29 are certified. The six left are F18_0.7, F18_0.8 and the 4 screws.
- **Cabling.** I had no project definition of a cable, so I used the natural one: the vertex sequence of Γ repeated m times with small integer offsets; consecutive strands join, which is the strand swap; the offsets are the noise. Because V is even, label parity is constant along strands, so (Γ_m)* is literally the cable of Γ* with offsets s_ju_j (equal as integer lists, 5/5). x, x₂, x* and x₂* all scaled by exactly m² (m = 2 on screw14, F14_0.7, S14_1.0 and sig14; m = 3 on F14_0.5). So the hypothesis x₂* ≤ 0 is exactly cable-invariant, provided the offsets are small relative to the tube separation. b does not scale by m² (for example 58 vs 28); (T) is not exactly cable-invariant, but G5 applies to Γ_m directly.

## G6

r = V/2 − 1 gives e^{2πirj/V} = (−1)^j e^{−iφ_j}, and s = V/2 − 2 gives (−1)^j e^{−2iφ_j}. So s_jp_j = (e^{−iφ_j}, e^{−2iφ_j}), the conjugate (an orientation-preserving map of R⁴) of the trigonometric moment curve.

A_j(Γ*) ≤ 1 is proved. D_j restricted to the curve is a nonzero trigonometric polynomial of degree ≤ 2 with zero mean, so it has ≤ 4 zeros. Three are at φ_{j−1}, φ_j and φ_{j+1}, which leaves at most one sign change among the non-adjacent edges.

Numerically, unperturbed-rounded screws with tiny noise for V = 8..30 all gave:
- x = rs;
- x(Γ*) = 2, x₂(Γ*) = 4 and x₂ = 4 − V;
- λ = −V, max A* = max B = 1 and b = V/2.

x(Γ*) = 2 is not proved; it is numerical only. On the stored perturbed screws: x* = 2, x₂* = 4, λ = −V.

## G7 (29 polygons, own code)

All of the following were exact on 29/29:
- the swap, σ equality, the λ bound and the per-sphere bound;
- the lune identity and λ = m∥ − m∥*;
- the G4 identity and E bounds;
- G5 both ways, and (T).

Max x₂(Γ*) = 4. x₂(Γ*) ≤ 0 holds on 21/29: F 8/11, σ-large 13/14, screws 0/4. Max min(x₂, x₂*) = 3. On screws x* = 2 and λ = −V. The largest x₂ − b − V/2 is −10. The p605 cross-check (x, x₂, b for Γ and Γ*) gave 0 mismatches.

| name | V | x | x₂ | b | x* | x₂* | σ | λ |
|---|---|---|---|---|---|---|---|---|
| F14_0.5..1.0 | 14 | 16..30 | −2..3 | 3..8 | 0 | 0 | 0 | −2..3 |
| F18_0.5 | 18 | 28 | 2 | 12 | 2 | 2 | 0 | 0 |
| F18_0.6 | 18 | 34 | 1 | 12 | 0 | 0 | 0 | 1 |
| F18_0.7 | 18 | 40 | −6 | 13 | 2 | 4 | 4 | −10 |
| F18_0.8 | 18 | 44 | −6 | 13 | 2 | 3 | 4 | −9 |
| F18_0.9 | 18 | 50 | −8 | 11 | 0 | 0 | 0 | −8 |
| L18a/b/c | 18 | 2 | 24/20/24 | 47/42/47 | −8/−4/−10 | −15/−2/−14 | 24/18/24 | 39/22/38 |
| L22a/b | 22 | 2 | 40/39 | 82/80 | −18/−18 | −21/−27 | 40/30 | 61/66 |
| S14_0.75/1.0 | 14 | 2 | 12 | 23/21 | −2 | −5 | 10/12 | 17 |
| S18_0.75/1.0 | 18 | 2 | 19/24 | 44/52 | −4/−8 | 0/−14 | 18/24 | 19/38 |
| S22_0.75/1.0 | 22 | 2 | 39/40 | 82/101 | −14/0 | −36/−43 | 30/40 | 75/83 |
| sig14/18/22 | 14/18/22 | 4/8/2 | 4/16/38 | 33/67/101 | 0/−6/−2 | 3/−15/−43 | 12/24/40 | 1/31/81 |
| screw14/18/20/24 | | 30/56/72/110 | 4−V | V/2 | 2 | 4 | 4 | −V |

(Full rows: rev/data_results.json and rev/run_data.log.)

## G8

**Method.** Exact hill climbs (rev/climb88.py).
- Objective: maximise x₂ − b − V/2 subject to x ≥ 1 and x₂* ≥ 1, mirroring to x ≥ 0.
- Second objective: maximise min(x₂, x₂*) subject to x ≥ 1.
- Random restarts at V = 8, 10 and 12, for 420 s each (14k–28k evaluations).
- Also from the data starts sig14, screw14, F18_0.7 and F18_0.8, for 360 s each.

**Results.**
- Best x₂ − b − V/2: −7 (V = 8), −8 (V = 10), −13 (V = 12), and −12 to −15 from the data starts. No counterexample was found.
- max min(x₂, x₂*) reached 5 at V = 12 (x = 4, b = 22). So "nothing has both above 4" is already false at V = 12, but (T) still has a margin of 23 there.
- The search is short and small-V; it is not evidence about large V.

## Do not build on
- "x(Γ*) = 2 on the moment polygon/screws" as a theorem: it is numerical only.
- "G5 extends Theorem E / supersedes σ ≤ 0": false as stated. The criteria are incomparable; use σ + min(0, m∥(Γ*)) ≤ 0.
- "Nothing has min(x₂, x₂*) above 4": refuted at V = 12 (value 5).
- Cable invariance of (T) itself (b does not scale by m²), and anything that depends on the project's own cable definition, which I did not see.
- The GUESSes in fable-reply1 (N, the 1/8 route, where counterexamples live), and the SKETCH E = Σφ_j.

## Safe to build on
- G1, G2, G3 (twist swaps A/B, fixes σ, μ, β; Γ* generic; x₂(Γ) = x₂(Γ*) + λ, λ = m∥ − m∥*, |λ| ≤ Σ⌈β_j/2⌉ ≤ ½Σβ + V/2, sharp on screws).
- G4 identity.
- G5 in its sharp form x₂ ≤ x₂(Γ*) + ½Σβ + V/2 (and symmetric).
- G6 algebra and A_j(Γ*) ≤ 1.
- Exact cable invariance of the sign of x₂(Γ*) under the natural cable model.

**Is G5 new?** G5 is a new but elementary corollary: the twist identity plus one alternation per sphere on the lune Δ_j ∪ Δ*_j. It is not a restatement of Lemma 45.3 + Theorem E, since it bounds m∥(Γ) − m∥(Γ*) jointly by ½Σβ + V/2 where the known lemmas give only Σβ + V. It is incomparable with, not stronger than, the already-known criterion σ ≤ 0 ⇒ (T).

## Files
rev/core.py, q88.py (primitives and quantities), selftest.py, run_data.py (+ run_data.log, data_results.json), xcheck.py (p605 cross-check), random_checks.py, negctl.py, cable.py, screws.py, climb88.py (+ climb_*.log, climbS_*.log).
