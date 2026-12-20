# Batch 76 cold review: Fable round 14 (P590 reply)

Code: `/home/claude/review76/work/` (`f14.py` library, `t1234.py` T1–T4 on the corpus, `t5.py` T5, `post.py` T3-iff and Cor 1b, `climb.py`/`climbF.py` climbs on H alone, `reeval.py` exact re-evaluation of climb optima). Logs are next to them (`t1234_761.log`, `t5_direct.log`, `t5_halves.log`, `post.log`, `climbW.log`, `climbT5.log`, `climbT5b.log`, `climbN.log`, `climbF.log`, `reeval.log`). All counts use exact integers. The only exception is the T5 quadrant coordinates, which are exact `Fraction`s, and the pencil of spheres, which is sampled with integer normals (24 directions inside climbs, 72–240 directions in re-evaluations). Project files were not modified.

## Plain-language summary

- **Fable's reduction is correct.** Notation matches the brief with no index shift. Proposition 1 holds exactly on all 224 corpus halves: 0 ≤ x(H) − Σφ_k − D_H ≤ 3n, and the observed slack is at most 1.6n.
- **The decoupling (Cor 1a) is correct, which is the important new fact.** The apexes q_k = p_{j(k)} are exactly the vertices of the other half. Each one enters only its own tip plane and its own Δ_k. K, x(H) and the crossing signs ε_kl depend on H alone. So the per-half target is the statement (L\*\*) about one n-gon H with n free apexes. There is one small caveat, about orientation (below).
- **On data the decoupled target (L\*\*) holds with a small constant.** For each tip we take the exact minimum over apexes inside each sampled sphere of the pencil (a 2-D dominance problem), then the minimum over the sampled pencil. That gives an estimate of sup_q D_H (exact up to the 3n slack).
  - On records and even screws it is strongly negative, about −n²/6 (rec21: x = 90, Σ min φ = 168, estimate −78).
  - Adversarial climbs on H alone (n = 10–22) reach only +4, +6, +7, +9.
  - Every polygon actually built from the optimal apexes had D_H < 0.
- **The isolated lemmas (N) and (W⁺) are much weaker than the target, and their sharp form is false.** Climbs find H with x = 24 and Σ_k min P_k = 1 (n = 18). So x − Σ min P = 23 ≈ 1.3n, while the true target value for the same H is about +5. R_k (the −Δ_k terms) carries the target on these polygons. (W⁺) is also ill-posed by about ±n until one fixes which half-sphere each tip uses. On the data I cannot tell whether (N) and (W⁺) fail at a linear or a superlinear rate: the climbs were short, and the n = 24 climbs were weak.
- **Recommendation.** Round 15 should attack (L\*\*) directly, or Cor 1b's necessary condition (Lemma Q without the S₀ term), which holds with a factor-2 margin on records. It should not go through (N)/(W⁺) unless the R_k term is put back in.

## 1. Definitions check

| Fable's symbol | brief §00/§3a | verdict |
|---|---|---|
| n = V/2, H = one half, v_k, h_k = [v_k, v_{k+1}] | §3a indexing | match |
| q_k := p_{j(k)}, j(k) = 2k+1 (ev) / 2k+2 (od) | §3a | match. p_{j−1} = v_k and p_{j+1} = v_{k+1} in both halves, so Δ_k = (v_k, q_k, v_{k+1}) and S_k = P_{j(k)} = span(h_k, q_k). No index shift. |
| D_k(·) = det(v_k, q_k, v_{k+1}, ·) | brief orients P_j by D(j−1, j, j+1, ·) | match. A K-crossing is + from the negative to the positive side, as in the brief. |
| S_k^± (half containing q_k / the other half) | new | well defined. Δ_k ⊂ S_k⁺ and −Δ_k ⊂ S_k⁻. |
| ε_kl = sgn det(v_k, v_{k+1}, v_l, v_{l+1}) | new | symmetric (even permutation). Checked: on S_k⁺ it equals the intersection sign of h_l with S_k⁺. |
| p_out, m_in, D_H | §00 | match. D_H = lk(Γ, K) − ½Σβ_k. I computed D_H directly with K = 10⁹(−v_i) + δ_i, δ ∈ [−10, 10]⁴, as in §3a. |
| x(H) = lk(H, −H) | §1 | match. Also checked: the ordered-pair chord count join_count(H, H, d) equals x(H) at every tested d (all tips of all 224 halves), so Fable's x/2 = deg(d) normalisation is right. |
| β_k, K ≈ −Γ_od perturbation | §3a: K perturbs −H, the same half | Fable uses K ≈ −H, which matches §3a. (The task text's "K ≈ −Γ_od" fits only H = Γ_od.) |
| "½β_k − K·Δ_k = φ_k" | | **Minor misstatement.** Exactly, ½β_k − K·Δ_k = p_out + m_in = φ_k + adj_k, where adj_k ∈ [0, 3] comes from the crossings of the perturbed edges −h_{k−1}, −h_k, −h_{k+1}. φ_k itself counts non-adjacent edges only. The 3n slack of Prop 1 is exactly Σ adj_k; it is not an extra error term. |

**Orientation caveat (affects Cor 1a's word "exactly").** The brief orients Γ so that x(Γ) = lk(Γ, −Γ) ≥ 0, and the proof chain (2x ≤ a + x₂) needs the bound only for such Γ. x(Γ) depends on the apexes. So "sup over Γ with Γ_ev = H" restricted to x(Γ) ≥ 0 can be smaller than the unrestricted sup. Hence (L\*\*) is *sufficient* for the per-half target. It is equivalent only if both orientations of Γ are required, which is how the brief's data were taken (|lk| − ½Σβ). This does not break anything. Also note that the per-half target is itself only sufficient for (Z″), which needs D_ev + D_od ≤ O(V), and the q's of one half are the H of the other.

## 2. Per-claim verdicts

- **Proposition 1: PROVED.** I re-derived it. Write the crossing point as c = αv_l + βv_{l+1} = a v_k + b v_{k+1} + t q_k. Substituting into det gives det(v_k, v_{k+1}, v_l, v_{l+1}) = −(t/α)·D_k(v_{l+1}).
  - K's edge −h_l crosses S_k at −c with sign + iff D_k(v_{l+1}) < 0.
  - The three translation rules follow, and so does φ_k = p_out + m_in on non-adjacent edges.
  - Each perturbed adjacent edge crosses S_k at most once, contributing 0 or 1. Hence x − Σφ − 3n ≤ D_H ≤ x − Σφ.
  - Exact test T1: 0 failures on 224 halves; slack in [0, 1.6n].
- **Corollary 1a (decoupling): PROVED** (with the orientation caveat above).
  - For H = Γ_ev, the vertex p_{2k+1} = q_k lies in exactly one tip plane P_{2k+1} of H. It is not in K (K = pert(−H)), not in x(H), not in ε_kl.
  - The tip planes of H are S_k = span(v_k, q_k, v_{k+1}), so each q_k affects only φ_k.
  - Any n-tuple of apexes gives a valid V-gon (v_0, q_0, v_1, q_1, …). Genericity is an open dense condition.
  - Hence sup_q D_H = x(H) − Σ_k inf_{q} φ_k(H; q), up to [0, 3n].
  - Verified constructively: for every H in T5 I built Γ from the optimising apexes and computed D_H directly. In every case x − Σφ(built q) equalled the predicted value and D_H was within the 3n slack.
- **Corollary 1b: PROVED.** Let q approach an interior point of h_k from either side of a chosen sphere S ⊃ h_k. Then −Δ_k becomes a sliver containing no crossings, and φ_k = P_k(S⁺) + #{ε = −1 in S⁻}. The two sides sum to #(H ∩ S) (non-adjacent edges), so min φ_k ≤ ½#(H ∩ S). Since the target implies (L\*\*) up to O(n), the target implies x ≤ ½Σ_k #(H ∩ S_k) + O(n) for every choice of S_k ⊃ h_k. The data support it with a factor-2 margin (table below).
- **Proposition 2: PROVED.** R_k ≥ 0, and P_k ≥ max(0, ω_k).
- **Lemma 2a: PROVED, and in fact with range ≤ 1, not ±2.**
  - As S⁺ rotates about C(h_k), the count ω changes only when S⁺ sweeps v_{k+2} (h_{k+1} is excluded) or v_{k−1}, by ±1 each time.
  - After a full turn ω returns to its starting value, so the two jumps cancel. Hence max − min ≤ 1 (for n ≥ 5).
  - T2: 12 random apexes per tip on all 224 halves give a maximum range of 1.
  - The phrase "ω_k = regularised lk(H, C(h_k))" is interpretation (SKETCH), harmless.
- **Lemma 2b: PROVED** (the ±1 is bookkeeping: the pair {k−1, k+1} belongs to tri_k).
  - For d = M(v_k + v_{k+1}) + q with M = 10¹², I checked exactly that d ∈ cone(h_k, h_l) ⇔ h_l crosses S_k⁺ (786 pairs, 0 failures).
  - I also checked x/2 = tri_k + ω_k (61 tips, 0 failures).
  - Consequence: Σ_k ω_k = (n/2)·x − Σ_k tri_k exactly. That is a cleaner form of Fable's warning.
- **(N), (W⁺): GUESS. The sharp (C = 0) forms are FALSE on data. Linear forms are unresolved, and (W⁺) needs a fixed half-sphere rule to be well posed.** See T4.
- **§3 link to Theorem 44.5 (SKETCH): not tested (T6 skipped for time).** Note that y = lk(Γ₁, Γ) depends on the perturbation Γ₁ (framing), so "Σω = x + y − z + O(n)" needs Γ₁ fixed before it can be tested.
- **§4 common-point remark: not checked.**

## 3. Tests

### T1–T4 on the corpus (224 halves)

Corpus: polys.collection (even), ex8, v18, v24, plus rand / even screw / random screw / record+1 at V = 8, 12, 16, 20, 24, 30, 40, and doubled records at V = 10, 14, 18, 26, 38. Here q_k are the real apexes.

| test | result |
|---|---|
| T1: 0 ≤ x − Σφ − D_H ≤ 3n | 0 failures / 224; max slack/n = 1.6; min slack 0 |
| D_H itself | max −1 (rand6), consistent with the brief |
| T2: range of ω_k over random apexes | max 1 (claim ±2); 0 cases > 2 |
| T3: x/2 = deg(d); iff; x/2 = tri_k + ω_k | 0 failures |
| T4: x − Σmax(0, ω_k) at the real q | max 2 (screwE40 half, n = 20) |
| T4: x − ΣP_k at the real q | max 2 (same) |
| x − Σω_k (no positive part) | ranges from −69 (dblrec38) to +18 (recpad40). Σω_k < 0 on 67 halves, so the positive part matters, as Fable warned. |

On records, Σω_k = ΣP_k = Σφ_k ≈ 2x − 3 (dblrec38 half: x = 72, Σφ = 141).

### T4 climbs on H alone (≈ 200 s per n, one core)

Scores are taken over both orientations of H. W = x − Σmax(0, ω_k) with one random half-sphere per tip. N = x − Σ_k min over the sampled pencil of P_k.

| n | W climb max (x) | re-evaluated W range over half-sphere choices | N on the same H | N climb max |
|---|---|---|---|---|
| 10 | 4 (x = 4) | [1, 4] | 4 | – |
| 12 | – | – | – | 6 |
| 14 | 14 (x = 18) | [4, 18] | 17 | – |
| 18 | 23 (x = 24) | [10, 23] | **23 (Σ min P = 1)** | 6 |
| 24 | 8 (x = 8) | [5, 8] | 3 | 2 (3 climbs only) |

Reading:
1. (N) and (W⁺) fail with C = 0 and have a deficit of order n (about 1.3n at n = 18). P_k can be driven to about 0 on almost every tip while x stays about 1.3n.
2. (W⁺)'s value moves by up to about n with the half-sphere choice (each ω_k by ±1), so the lemma must specify the half (for example min over halves, which turns it into a form of (N)).
3. Growth: 4, 14, 23 at n = 10, 14, 18 is consistent with linear growth (slope about 2.4) and does not show a superlinear failure. The n = 24 climbs were too short to decide.

### T5: the decoupled target

The estimate is x(H) − Σ_k min_q φ_k. Exact quadrant minimisation for each sampled sphere, over both halves. Each optimum is confirmed by building Γ and computing D_H directly.

| H | n | x | Σ min φ | sup estimate | D_H of the built Γ |
|---|---|---|---|---|---|
| rec7 … rec21 | 7–21 | 6, 12, 20, 30, 42, 56, 72, 90 | 7, 18, 33, 52, 75, 102, 133, 168 | −1, −6, −13, −22, −33, −46, −61, −78 | −10 … −100 |
| screwE8 … screwE20 | 8–20 | 6 … 72 | 9 … 140 | −3 … −68 | all < 0 |
| rand8 … rand20 | 8–20 | 0–2 | 1–22 | −1 … −22 | all < 0 |
| halves of screwE/recpad/dblrec (V = 14–40) | 7–20 | 0–30 | 0–52 | max **+2** (screwE16, screwE32 halves) | all < 0 |
| T5 climb optima (re-evaluated with 240 sphere directions) | 10, 14, 18, 22 | 4, 6, 6, 14 | – | **+4, +6, +5, +9** | −9, −14, −18, −19 |
| seeded from the (N)-counterexample H (n = 18, x = 24) | 18 | 24 | 17 | **+7** | −14 |

On every record and screw, min φ_k = min P_k: the triangle term can be zeroed. But on the (N)-bad polygons min φ ≫ min P, so R_k is what saves the target there. The sampled pencil gives only an upper bound on the true min φ, so the true sup can be slightly higher than these estimates. Even so, every value of order +n or more stays absent.

### Cor 1b's necessary condition: x − ½Σ_k min_{S ⊃ h_k} #(H ∩ S) (200 sphere directions)

| H | rec9 | rec13 | rec17 | rec21 | rec25 | screwE12 | screwE20 | rand12 | rand20 |
|---|---|---|---|---|---|---|---|---|---|
| x | 12 | 30 | 56 | 90 | 132 | 20 | 72 | 2 | 2 |
| value | −10.5 | −28.5 | −54.5 | −88.5 | −130.5 | −22 | −78 | −13 | −43.5 |

On records ½Σ min # ≈ 2x: a factor-2 margin, matching Fable's torus heuristic.

T6 was not run.

## 4. Verdict and recommendations

- **Is (W⁺) or (N) plausible?** Only as linear-loss statements, and the data are not reassuring. Short climbs already reach a deficit of about 1.3n, with Σ_k min P_k ≈ 0 on an H with x = 24, and the trend 4 → 14 → 23 is steep. A sharper climb (longer runs, n = 24–40) could plausibly show superlinear growth. If it does, that refutes (N)/(W⁺) but not the target. (W⁺) must first be made well posed: fix the half-sphere per tip.
- **Does the decoupling change the target?** Yes, substantially, and it is correct. The target is now (L\*\*), a statement about one n-gon H in which each tip independently gets its worst apex. That is cleaner than anything involving spokes, S₀, u\* or θ. The brief's routes 1–3 are all superseded for the per-half target.
  - The orientation caveat makes (L\*\*) sufficient rather than exactly equivalent. That costs nothing if (L\*\*) is true.
  - On data (L\*\*) holds with a constant of at most about +9 up to n = 22, and the records' margin grows like −n²/6.
- **What round 15 should ask:**
  1. Prove (L\*\*) directly, keeping R_k. Concretely, prove for each k a lower bound of φ_k = P_k + #{ε = −1 in S⁻} + min_quadrant(signed −Δ_k count) by a chord-degree quantity whose sum over k is ≥ x − Cn. Lemma 2b (x/2 = tri_k + ω_k) suggests one: bound the ε = −1 crossings in S⁻ against tri_k.
  2. As a first milestone, prove the necessary condition of Cor 1b: x(H) ≤ ½Σ_k #(H ∩ S_k) + Cn for all spheres S_k ⊃ h_k, i.e. Lemma Q without the S₀ term. It has a factor-2 margin on records and is a clean, S₀-free statement.
  3. Ask Fable to state (N)/(W⁺) only with a fixed half-sphere rule and to explain the counterexample shape: x ≈ 1.3n with min P ≈ 0 on almost all tips.
  4. Our side: longer T5 and (N) climbs at n = 24–40 with denser pencils, plus an exact pencil-cell enumeration in place of sampling, to decide whether the (N) deficit is linear and whether T5 stays O(1).

Process note: limits were respected (2 cores, about 35 min wall). One ~10 s re-evaluation briefly overlapped two running climbs. All processes were started by me and ended on their own timeouts. Nothing was sent anywhere.
