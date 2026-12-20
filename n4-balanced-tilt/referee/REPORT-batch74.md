# Batch 74 cold review: our balancing step (brief §3) and Fable round 12 (P587)

The referee's exact integer code is in `work/`: `lib74.py`, `t5.py`, `tE.py`, `tY.py`, `climb5.py`, `cert15.py`, and a re-run of `cert46.py`. Logs are in `work/*.log`. The code reuses `core`/`qlib`/`t73lib` from `arch/review73/work`. Nothing was posted, committed or emailed. Compute used: about 40 core-minutes on 2 cores.

## 0. Bottom line

- **The balancing step is PROVED. κ ≤ (497 − 5√265)/3072 ≈ 0.135288 is confirmed.** It holds with x ≤ ((497−5√265)/1536)V² + (67/16)V. Every constant was re-derived by hand. The cert46 re-run reproduces 2385 exact dual certificates, with a maximum of x* + 1.19·10⁻⁷ (grid width), so the full Addendum-44 LP adds nothing.
- **Fable's PROVED items check, with one predicate error.** Lemma E1, Lemma E2, the chain identity, regime I, the ray no-go and Lemma B are all fine.
  - The doubly-blocked predicate "p_i ∈ cone(c, c′)" is correct only in regime I.
  - In general the correct test is **±p_i ∈ cone(c, c′)**.
  - With the corrected test, **every joint of every torus record and even screw is doubly blocked**. Fable's version reports 0 such joints.
- **Theorem E and its Corollary (the C = 1 row in the Theorem-S chart) have a real GAP.**
  - To merge Q_j^± with Δ_j, the same curve has to meet both. In Theorem S that curve is K̃_±.
  - This brings in E_Σ(Γ) − E_Σ(H), plus a crossing-sector surcharge on every tip plane whose merged region meets both hemispheres. That is most tip planes (81% on average on data).
  - The proved bound on these extras is Θ(V·μ_min), i.e. up to about 2b in total. As proved, the route gives **|x₂| ≤ 3b**, worse than the present row.
  - On data the extras are tiny (|E_Γ − E_H| ≤ 6).
- **New, from this referee: drop Σ and merge inside Lemma Q with short g arcs.** This gives a row that is rigorous apart from one quantity:
  **|x₂| ≤ 1.5·b + Ξ_short(s) + 2.25V for every spoke choice s.**
  - Here Ξ_short(s) = Σ_j max(0, |T_j| − ½β_j(K)) is the merged overcharge.
  - **On every real polygon tested, min_s Ξ_short = 0.** That covers 72 + 76 polygons up to V = 30 and 41 adversarial climbs (about 4.8k scored polygons).
  - If Ξ_min = O(V), the exact LP certificate (`cert15.py`) gives **κ ≤ 19/144 ≈ 0.131944**.
  - This is the recommended round-13 target.

## 1. Verdicts

| Claim | Verdict | Notes |
|---|---|---|
| Ours §3: tilt counts (+3 own parity, +2 other), 2m ≤ μ_min + 3 for both halves | **PROVED** | Generic minors: no other vertex lies on P_{j*}. Edges touching P_{j*}: own half f_{j*}, f_{j*±2}; other half f_{j*±1}. Each crosses a small tilt at most once, since arcs are < π. Strict crossings ≤ μ_{j*} by 45.3(b). g1 logs: tilt excess ≤ 0 everywhere, and +3 is attained. |
| r = m | **PROVED** | Σ = −Σ. The perturbation of −H must be ≪ the tilt (true in g1: 10⁻⁸ against 10⁻⁵). |
| \|x₂\| ≤ Σμ + 1.5μ_min² + 9μ_min + 2V + 13.5 | **PROVED** | Per half: ½Σ_own(μ_j + 3) + 3m² with 3m² ≤ ¾(μ_min+3)². Then add \|m∥\| ≤ ½Σμ + V/2. |
| ≤ 2b + 6b²/V² + 6.5V (V even); 5.5V (V odd: t = 5, β ≤ 2μ, 2m ≤ 2μ_min+5, factor ½) | **PROVED** | Uses μ_min ≤ Σμ/V ≤ 2b/V and μ_min ≤ (V−4)/2. For V even, 9μ_min + 13.5 ≤ 4.5V. For V odd, 7.5μ_min + 9.375 ≤ 3.75V and 1.25V + 0.5V = 1.75V. |
| L1 x ≤ 9V²/32 − 5b/16 + 67V/16; L2 x ≤ V²/4 + b/2 + 3b²/V² + 3.25V; κ ≤ (497−5√265)/3072 | **PROVED** | 8x ≤ ½V² − 1.5V + 3.5(½V² − b) + b + 35V. The lines meet where 96β² + 26β − 1 = 0. Since 3.25 < 67/16, the linear term is 67V/16. |
| Full A44 LP adds nothing (cert46) | **CONFIRMED** | Re-run: 2385 intervals, rigorous max 432923/1600000 = x* + 1.19·10⁻⁷, active certificate U = 9/32 − 5b/16. The two lines give the exact value. |
| Fable §0 (check of §3) | **PROVED** | Agrees with the above. |
| §1 chain identity, ∂(W_ev + Σ_{j odd}Δ_j) = Γ, T_j = K·(Q_j + Δ_j), c_j = e_{j−1}+e_j+γ_{j+1}−g_j−γ_{j−1} | **PROVED / CONFIRMED** | I(H, −Δ_j) = K·Δ_j: negating all four vectors fixes det. The f_j cancel. Identity ΣT + K·Y₀ = lk(Γ,K) holds exactly for random spoke and g choices (2 per half and parity, all instances, 0 failures). Fable's γ_{j±1} are indexed by vertices of Γ, i.e. Lemma Q's γ_k, γ_{k+1}. |
| Lemma E1 (range 1 ⇔ c_j simple) | **PROVED** (generic) | A transverse self-crossing gives values w, w±1, w±1±1 in its quadrants. A simple curve gives two values. T1: 16 064 plane/spoke/g instances, simple ⇒ range ≤ 1 with 0 failures. Non-simple ⇒ quadrant range ≥ 2 failed in 2 of 9632 (one screwE10). Not reproduced in 6 re-tilts; I read it as quadrant-sampling resolution, not a counterexample. The remark "g ↔ complement changes T_j by a hemisphere absorbed in Y₀" is right: the change is a closed 2-cycle. |
| Lemma E2 | **PROVED** | On S² a one-crossing curve has values {c−1, c, c+1}. Then T = (P−M)(L₁) − (P−M)(L₂), with P₁ + P₂ ≤ β/2 and M₁ + M₂ ≤ β/2. T3: 7032 one-crossing planes, 0 failures of the E2 inequality and 0 of E2 ≤ min_ℓ\|I(K,L_ℓ)\|. |
| "\|T_j\| ≤ β_j always (range ≤ 2)" | **PROVED with caveat** | Needs every arc of c_j to be < π. Then a great circle meets c_j at most 5 (hence 4) times and range ≤ 2. With a long g (2 pieces), range ≤ 3. |
| Sign convention (T2) | **CONFIRMED** | T_j = Σ_{K∩P_j} ε·wind(x) exactly on all 16 064 instances, with ε = +1 entering n_j > 0. |
| Regime I: simple ⇔ neither ray enters; at most one enters; small lobe τ_j | **PROVED / CONFIRMED** | The cevian argument is fine. Test, regime-I planes with disjoint spokes: 0 failures. |
| Right/left-blocked determinant predicates; c, c′ formulas | **PROVED / CONFIRMED** | Checked against the geometric "enters" test (exact cone coordinates): 0 mismatches out of 952 / 972 blocked joints. |
| Doubly blocked ⇔ both blocked and p_i ∈ cone(c, c′) | **GAP (regime-I-only)** | The entering directions are opposite iff **±p_i ∈ cone(c,c′)**. The −p_i case means d(p_i,c) + d(p_i,c′) > π, which cannot happen when c, p_i, c′ lie in one open hemisphere (regime I). Fable's predicate disagreed with geometry on 396 joints; the corrected one on 0. |
| No-go for ray re-choice (regime I) | **PROVED / CONFIRMED** | 0 failures. I did not record how many regime-I doubly-blocked joints were tested. On data most doubly-blocked joints are not regime I. |
| Lemma B | **PROVED** | Elementary: alternation on ∂U and K·∂C = 0. |
| Regime II rule | **SKETCH, partly CONFIRMED** | "Exactly one enters ⇒ non-simple": 0 counterexamples. "Neither enters ⇒ simple" fails 410 times, always with crossing spokes; with disjoint spokes (Fable's "V's disjoint"), 0 failures. "Both enter": 282 simple / 210 non-simple; the q_j-beyond-S₀ clause was not tested. |
| No-go for regluing | **UNTESTED** (local SKETCH) | Plausible. Irrelevant on data, because Ξ_min = 0 anyway. |
| Theorem E (Theorem-S transfer) | **GAP** | See §2. The missing Y-terms are E_Σ(Γ) − E_Σ(H) and Σ_{j∈J′} min(½β_j, r), with J′ = tip planes whose merged region meets both B±. |
| Corollary (all c_j simple ⇒ \|x₂\| ≤ b + 6b²/V²) | **GAP** | Same cause. Also "screws and records are 5-point convex" is **REFUTED**: every joint of rec9–31 and screwE8–30 is doubly blocked (corrected predicate). screw(V,3,1) and screw(V,2,1) have no blocked joints. |
| Free strengthening (either tip parity per K-half) | **PROVED** (in the Lemma Q version below) | ∂(W_od + Σ_{j even}Δ_j) = Γ as well. Each half crosses P_j of either parity ≤ μ_j times. |
| GUESS: Ξ_min = O(V) | **Unfalsified, strongly supported** | T5: min_s Ξ = 0 on every instance (§3). |
| Intermediate C = 1 + Σ_bad β/Σμ | **Correct as a per-polygon statement, but superseded** | Ξ only counts overcharge, and bad planes on data do not overcharge. Its Y-term inherits the §2 gap. |
| §4 one-sided Theorem S remark | **Correct** | Only x₂'s upper bound is used. |
| T8 (x(H) vs 2·lk(H̃₊, −H̃₋)) | **UNTESTED** | My push construction made H̃₊ and −H̃₋ meet (degenerate); not fixed in time. |

## 2. The Theorem E gap, in our notation

Merging needs one curve to meet both Q_j^± and Δ_j. In Theorem S the Q-pieces are met by K̃_± (K split along Σ), so Δ_j must be too. By Lemma S0 applied to the cycle Γ:

  lk(Γ,K) = lk(Γ,K̃₊) + lk(Γ,K̃₋) − E_Σ(Γ).

The unmerged proof only pays E_Σ(H). The merged one pays E_Σ(Γ), and the difference is Σ_j Λ̃·Δ_j. In addition, every tip plane whose merged region reaches both hemispheres carries both W_j^+ and W_j^−. That is the crossing-sector situation of Theorem S, at a cost of min(½β_j, r) per plane. In Theorem S this situation arises only on the 2m crossing edges of H; here it arises on up to n tip planes.

Worst-case proved size:
- #(Γ∩Σ) ≤ A_{j*} + 3 ≈ V in the small-b regime.
- Per half the extra is ≤ (V/2)r + (V/2)r with r ≤ (μ_min+3)/2. That is ≈ Vμ_min/2 ≤ b per half, so |x₂| ≤ b + 2b.

Data (`tE`, 71 polygons, 264 half/Σ instances, V ≤ 30):
- The S0 identity holds for Γ and for H on all instances.
- |E_Γ − E_H| ≤ 6, with |E_Γ − E_H| ≤ 0.75·m_H·r.
- 81% of tip planes have Δ_j ∩ Σ ≠ ∅, and 100% on screws.

So the gap is in the proof, not in the data.

## 3. The referee's Lemma-Q merged row (no Σ needed)

**Setup.** K-half H_K, chain half H (either parity), n = V/2. S_j = P_j for the tips of H; S₀ = tilt of P_{j*} with j* = argmin μ. The spoke at chain vertex k is ±y_k with y_k = C_k ∩ S₀, sign s_k free. All g_k are the **short** arcs.

**Identity.** lk(Γ, K) = Σ_k T_k(s) + K·Y₀(s), exactly, for every s (verified; 0 failures).

**The Y₀ term.** ∂Y₀ is a closed polygon of n short arcs on S₀. A great circle meets each short arc at most once, so the range of Y₀ is ≤ ⌊n/2⌋ and |K·Y₀| ≤ ⌊n/2⌋·c₀/2, with c₀ = #(K∩S₀) ≤ μ_min + 3.
- Check: 304 instances, 0 failures.
- The bound is attained in small cases (ratio 1.0).
- Largest |K·Y₀| observed: 10.

**The T term.** Σ_k |T_k| ≤ ½Σ_k β_k(K) + Ξ_short(s), with β_k(K) ≤ μ_j + 3.

**Summing over both K-halves** (the natural parities give ½Σ_all μ):

  **|x₂| ≤ ½Σμ + (V/4)μ_min + Ξ(s) + 2.25V ≤ 1.5b + Ξ(s) + 2.25V.**

**Status.**
- Everything except Ξ is rigorous.
- On data, row_bound − 1.5b ≤ 1.0·V and |x₂| − row_bound ≤ −3.
- The row C = 1.5, c = 0 gives exactly **19/72 for x/V², i.e. κ = 19/144**. Two lines meet at b = V²/18; exact certificate over the full LP (`cert15.py`: 360 intervals, rigorous max = 19/72).

## 4. Tests (exact integers)

| Test | Instances | Failures |
|---|---|---|
| cert46 re-run | 2385 intervals | 0 (max x* + 1.2·10⁻⁷) |
| Merged identity ΣT + K·Y₀ = lk(Γ,K), random s and g | 72 polygons × 8 half/parity combos × 2 | 0 |
| T1 Lemma E1 (simple ⇒ range ≤ 1; non-simple ⇒ range ≥ 2) | 16 064 / 9632 | 0 / 2 inconclusive (sampling) |
| T2 T_j = Σ ε·wind | 16 064 | 0 |
| T3 Lemma E2 | 7032 one-crossing planes | 0 |
| T4 right/left blocked vs geometry | 952 / 972 blocked joints | 0 |
| T4 doubly blocked, Fable's predicate | 452 geometric doubly-blocked joints | **396 mismatches** (corrected predicate: 0) |
| Regime I rule; regime II "one enters ⇒ non-simple" | 2328 / 2648 plane-combos | 0 / 0 |
| T5 min_s Ξ over 2^{V/2} spokes (exact cyclic DP, both g, both chain parities, Σ from argmin μ and argmin B) | 72 polygons (random V 6–20, even screws V 8–24, screws (2,1),(3,1),(3,2), doubled records, stored and g3 optima) | **Ξ_min = 0 everywhere** (also with short g only, and for each parity separately) |
| T5 climb maximising Ξ_min (tie-breaks: tight planes, unavoidable non-simple planes) | 41 climbs × ≤120 steps, V 10–16 | Ξ_min stays 0. Up to 5 non-simple planes are unavoidable (even screws, from T5: 0 at V = 8, 10, growing to 4–5 at V = 24), but they never overcharge. |
| T6 blocked joints | rec9, 15, 21, 31; screwE8–30; screws (2,1), (3,1) | records and even screws: all joints doubly blocked (corrected); (2,1), (3,1): none |
| T7 Theorem E numerically | — | reduces to T3 plus the identity; the Y-transfer is §2 |
| §2 E-terms (tE) | 264 | S0 identity 0 failures; \|E_Γ − E_H\| ≤ 6 |
| §3 row (tY) | 76 polygons, 304 rows | 0 |

Relaxation note: everything above is on real polygons. No relaxation-only counterexample came up.

## 5. The constant

- **Proved: κ ≤ (497 − 5√265)/3072 ≈ 0.135288** (balancing step), with x ≤ ((497−5√265)/1536)V² + (67/16)V.
- Nothing better is proved this round.
- **Conditional on Ξ_min = O(V)** (Lemma-Q merged, short g): κ ≤ 19/144 ≈ 0.131944. That is −0.00334 from the present value, and better than pure Y removal at C = 2 (7/52).
- Conditional on additionally |K·Y₀| = o(V²) (data: ≤ 10): x₂ ≤ b + o(V²), i.e. **κ = 1/8**.

## 6. What next (Fable round 13)

1. **Main target.** For each half, choose spoke signs s with short g arcs so that Σ_j max(0, |T_j| − ½β_j(K)) = O(V), or any o(V²).
   - State it in the S₀ chart: S₀ = tilt of P_{j*}, regimes I/II as in round 12.
   - The obstruction is the doubly-blocked joints in the corrected sense (±p_i). These are everywhere on records and even screws, yet the overcharge is 0 there. So the proof must use Lemma E2's sign structure: lobe surplus is ≤ the K-crossings inside τ_i, where K = −H_K is the antipodal half.
   - Hint from data: unavoidable non-simple planes carry balanced lobes.
2. **Second target.** |K·Y₀| = o(V²) for Y₀ ⊂ S₀ bounded by the short-arc spoke polygon. This is a single-sphere problem (K crosses S₀ about μ_min times, with range ≤ n/2). Together with item 1 it gives 1/8.
3. **Ask Fable to state Theorem E's Y-term honestly in the Σ chart,** including E_Σ(Γ) − E_Σ(H) and the J′ sector terms. Or drop the Σ chart for the Lemma-Q version above.
4. **Housekeeping for A46.** Write the balancing step up as is (κ ≈ 0.135288). Correct the doubly-blocked predicate to ±p_i before quoting it anywhere.

Not checked: the "q_j beyond S₀" clause of regime II, the regluing no-go, T8, V odd for the merged chain, and the count of regime-I doubly-blocked joints in the no-go test.
