# Batch 70 cold referee: Fable round 9 (P583), skip splitting (2026-12-19)

I worked only in /home/claude/review70 (scripts and logs in work/). Nothing was pushed, posted or emailed.

- All linking numbers, crossing counts, A_j, B_j and triangle intersections are exact integers. They come from the batch-67/69 primitives (core.py, selfq.py, r69.py, copied unchanged) plus my new r70.py.
- In r70.py:
  - I(X, ±Δ_j) is the exact signed arc–triangle intersection (`arc_meets_tri`), with the same orientation convention as `lk_fan`.
  - Hemisphere tests use an exact integer functional.
- The LPs are leading-order relaxations (scipy HiGHS) built on lp69/lp69b.
- Compute: about 35 core-minutes in total. Only my own pids were run and stopped.

## 1. Proof check

| Claim | Verdict |
|---|---|
| Boundary identities: Σ_{j odd}∂Δ_j = Γ − Γ_ev, Σ_{j even}∂Δ_j = Γ − Γ_od (V even); Σ_j ∂Δ_j = 2Γ − Γ⁽²⁾ (V odd) | **CONFIRMED.** ∂Δ_j = e_{j−1} + e_j − f_j, and the e-pairs over j of one parity partition Γ. The code checks that {f_j : j odd} is exactly the edge set of Γ_ev, and that for V odd {f_j} is exactly the edge set of the single V-gon (p_0, p_2, …). |
| (S1) x₂ = x(Γ_ev) + x(Γ_od) + m∥ | **CONFIRMED (PROVED).** It uses lk(∂Δ, C) = I(C, Δ), and I(−C, Δ) = I(C, −Δ) because the antipodal map has det(−I₄) = +1. |
| (S2) x₂ = 2lk(Γ_ev, −Γ_od) + m× | **CONFIRMED (PROVED).** It also uses lk(Γ_od, −Γ_ev) = lk(Γ_ev, −Γ_od), which was checked exactly every time. |
| (S3) x₂ = ½x(Γ⁽²⁾) + ½Σm_j (V odd) | **CONFIRMED (PROVED).** |
| "No push-off needed" | **CONFIRMED.** Every pair used is disjoint for generic vertices. The only contacts are vertices p_{j±1} or p_j of Γ_ev or Γ_od lying on ∂Δ_j, which is never in −Δ_j. The code's antipodal-shared-vertex rule returns 0 exactly there. That is correct, because such an arc meets P_j only at that vertex. |
| Budget lemma: f_i crosses P_j iff exactly one of e_{i−1}, e_i does; #(Γ_ev ∩ P_j) ≤ min(A_j, B_j) | **CONFIRMED (PROVED).** Detail: the pairs that contain an adjacent edge give only touches at p_{j±1} or p_j, or f_j ⊂ P_j itself. So the count of transversal crossings is ≤ min(A_j, B_j) with no +O(1). For V odd the analogue is #(Γ⁽²⁾ ∩ P_j) ≤ 2min(A_j, B_j), since the A/B pattern along a linear sequence changes at most 2·min times. |
| Alternation: \|I(Γ_ev, R)\| ≤ ½min + ½ | **CONFIRMED (PROVED).** Γ_ev minus P_j is a single arc, so the signs alternate and the signed count is ≤ ⌈N/2⌉. For V odd, Γ⁽²⁾ minus P_j is two arcs, giving \|m_j\| ≤ min_j + 1. That is what makes the stated "½Σmin + V/2" correct for V odd. |
| \|m∥\|, \|m×\| ≤ ½Σmin + V/2 ≤ min(a, b) + V/2; V odd: \|x₂ − ½x(Γ⁽²⁾)\| ≤ ½Σmin + V/2 | **CONFIRMED, and sharp.** Equality holds on the even screws (V/2−1, V/2−2), where m∥ = −V and ½Σmin = V/2, and on screw(7; 2, 1) for V odd. So the +V/2 term is needed. **Fix:** the reply uses a = ½ΣA_j, while batch-69's "2x ≤ a + x₂" uses the perturbed count a = ½Σ#(Γ₁ ∩ P_j) = ½ΣA_j + O(V). Harmless at O(V). |
| Consequence: x₂ ≤ min(a, b) + σ + V/2 | **CONFIRMED.** |
| Theorem E | **CONFIRMED (PROVED).** A geodesic cone inside H misses −H, so x(Γ_ev) = x(Γ_od) = 0. Combined with 2x ≤ a + x₂ and a + b = V(V−4)/2 + O(V), this gives x ≤ V²/4 + O(V). It does strictly contain "Q in an open hemisphere". |
| B ≡ 0 corollary (V even) | **CONFIRMED, and can be stated more strongly.** With B_j = 0, Γ_ev and Γ_od make no transversal crossings, so m∥ = m× = 0 exactly. With Theorem C's hemisphere, x₂ = 0 exactly, not merely \|x₂\| ≤ V/2. |
| Bonus: lk(Γ_ev, −Γ_od) = 0 | **CONFIRMED.** Fable's polytope argument holds: Q_ev = −Γ_ev and Q_od = Γ_od are disjoint edge cycles on the sphere ∂conv(Q). It also follows in one line from (S1) and (S2): τ = x₂ − m× = σ + m∥ − m× = 0. |
| §3 "naive σ = o(V²) false" (SKETCH) | **CONFIRMED.** On fully doubled records, σ = 2x(Γ′) exactly (24, 40, 60 for n = 9, 11, 13), and b ≈ n² ≈ V²/4. |
| §3 recursion gives only κ ≤ 1/6 | **CONFIRMED** (arithmetic). |
| §4 "a counterexample needs both halves far from hemispherical" | **GAP (wording).** Only σ ≥ cV² follows, so at least one half has \|x\| ≥ cV²/2, not both. |
| §4 "needs b ≲ (9/64)V²" | **GAP / unjustified.** From b < x₂ ≤ min(a, b) + σ one gets only b − a < σ ≤ (9/64)V² (when a < b). I see no route to a bound on b itself. |
| §4 doubled family (SKETCH) | **CONFIRMED at leading order, exact data.** Observed x₂ = (n−3)(m−1)/2 exactly on all doubled samples (≈ θn²/2), b ≈ θ(1+θ)n²/2 (within about 5%), and x₂ − b ≈ −θ²n²/2 − O(V); for example −47 at n = 17, m = 8. (Z″) holds there. |
| §4 subdivision at t (heuristic) | **Consistent.** At middle t, x₂ drops back toward the record value while b still rises; at t near 0 or 1 it behaves like doubling. Max x₂ − b = −4 (t6.log). |
| GUESS 7: ΣB_j = 0 for ((−1)^j e^{ijπ/V}, (−1)^j e^{3ijπ/V}) | **ΣB = 0 CONFIRMED (V = 7..23), but it is not new.** This polygon is the torus record reparametrised (α, β ≡ −(V−1)/2, −(V−3)/2 mod V), with the same x. The records were already known to have b = 0. **Fable's conclusion is REFUTED:** Q = alt(record) is not centrally symmetric, and it lies in an open hemisphere for every choice of starting vertex (exact functional, V = 7..17). For odd records, S3 is exact with m_j ≡ 0 and x(Γ⁽²⁾) = −(V−3). |

## 2. Exact tests

1. **(S1), (S2), (S3), the budget lemma and alternation (t1_lemmaS.py, t7):**
   - Polygons: 403 = 330 random (V = 6..16), torus records (V = 7..17), 33 screws, 34 stored optima from p577, p581 and review69, the P580 examples, plus 20 climb optima and doubled records.
   - **0 failures.** Max excess over every bound was 0; the bound is attained.
2. **Theorem E (t2_thmE.py):**
   - 350 samples with Γ_ev and Γ_od in independent random hemispheres, plus about 30 hill climbs maximising \|x\| under the constraint (V = 12, 16).
   - **0 failures:** x(Γ_ev) = x(Γ_od) = 0 and x₂ = m∥ every time.
   - Max 2\|x\| − a − x₂ = −3; max \|x\| − V²/4 = −7.
   - Observed \|x₂\| ≤ 2 throughout, far below ½Σmin.
   - The climbs reached only \|x\| = 10 at V = 12 and 18 at V = 16, so the hypothesis is not stress-tested near V²/4.
3. **B ≡ 0 even band polygons (t3):** 202 polygons, V = 8..20. All had x₂ = m∥ = m× = σ = τ = 0, both halves hemispherical, and max \|x\| = 2.
4. **σ near records (t5, t1):**
   - Odd records: σ = −(V−3)/2 and m = 0.
   - Even screws: σ = 4, m∥ = −V, b = V/2.
   - On all perturbations keeping \|x\| ≥ 0.95·x_rec (V = 10..17): σ stayed O(1) or O(V), and min(b − m∥ − σ) ≥ 4.
   - So yes: near the extremum, (S) is a perturbation of the Theorem-E/record regime.
5. **Anneal x₂ − b:**
   - Partially doubled records, θ = 0.1, 0.2, 0.3 (V = 13, 15, 17): best −3, −4, −4.
   - Even screw (V = 16): best −5.
   - Static doubled family: always ≤ −4, going like −θ²n²/2.
6. **GUESS x₂ ≤ ½Σmin + O(V) (x ≥ 0 orientation):**
   - Climbs at V = 11 (random start), 13 (record), 14 (screw) and 15 (doubled θ = 0.3): best −1, −1, −6, −3.
   - **Not falsified, with no positive excess found at all.**
   - The unsigned form \|x₂\| ≤ ½Σmin is false by O(V): (V−3)/2 on odd records and +1 on even screws. It survives only with the O(V) term.

Logs: work/c70_*.log, c70best_*.json, t1_seed7.log, t2_thmE_*.log, t3.log, t4.log, t5.log, t6.log, t7_recheck.log.

## 3. The §5 LP (lp70.py, lp70b.py)

**The σ/τ route cannot move κ. REFUTED as a route; this answers Fable's "could not tell".**

- I added the variable σ with |x₂ − σ| ≤ min(a, b) and |σ| ≤ c, on top of the full octant LP (Γ side and Q side).
- **Result: max x = min(9/32, 1/4 + c/2)**, exactly, scanned over c from 0 to 9/64.
- So σ cuts the vertex only if c < 1/16, which needs κ_x′ < 1/8. That is impossible, since records have κ_x ≥ 1/4.
- The κ′ iteration therefore sits at 9/32 from the first step.
- τ with |τ| ≤ 1/4 or 1/8 also does nothing; only τ = 0 reaches 1/4.
- Doubled records have σ ≈ τ ≈ V²/8 > V²/16, so no universal bound on σ or τ of the needed size exists.

**Useful positive finding:** the LP vertex has b = 0, so any linear weakening of (Z″) already cuts.

| Added constraint | κ ≤ |
|---|---|
| x₂ ≤ b | 1/8 |
| x₂ ≤ 1.5b | 19/144 |
| x₂ ≤ 2b | 7/52 |
| x₂ ≤ 3b | 23/168 |
| x₂ ≤ 10b | 43/308 |
| x₂ ≤ 100b | 0.1405 |

By (S1), x₂ ≤ Cb follows from **σ ≤ (C−1)·b + o(V²)**, a "quantitative B ≡ 0 ⇒ hemisphere" statement. On doubled records σ/b ≈ 1/2.

## Bottom line

- Round 9 is correct where it says PROVED: Lemma S, the budget and alternation bounds, Theorem E, the B ≡ 0 corollary and the bonus. All are exact, with 0 failures and the bounds sharp. The faults are two loose §4 sentences, a wrong conclusion in GUESS 7, and the a-versus-perturbed-a constant.
- **It does not move κ below 9/64 and does not close 1/8.**
  - (Z″) is reduced exactly to (S), σ + m∥ ≤ b + o(V²), which is still unproved.
  - The proposed LP use of σ and τ provably cannot cut the 9/64 vertex.
- Best next target: σ ≤ C·b + o(V²) for any constant C. Any such C beats 9/64. For example, σ ≤ b gives x₂ ≤ 2b, hence κ ≤ 7/52; σ ≤ o(V²) on top of the m∥ bound gives κ = 1/8. No counterexample was found to (Z″) or to x₂ ≤ ½Σmin + O(V).
