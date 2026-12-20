# Batch 77 cold review: the G_k identity (§2.3) and the Reduction Theorem (§2.4) of dry run 15d

## Plain-language summary

- **The identity is correct.** It is exact chain algebra plus the per-tip form of Theorem A's sign rule. One convention has to be fixed. An edge [p_k, p_{k+1}] of W lies on the sphere S_k, which also contains h_k, so W meets H at a positive fraction of tips, not only in degenerate cases (in our tests, roughly a third to a half of all W-edges). Then lk(H, W) is undefined. Fix: compute every lk against one small fixed pushoff H′ of H. With that, the identity holds exactly. It passed independent tests on records, random polygons and 4 of the 5 T > 0 polygons (n = 14, 18, 22, 24; the n = 30 run was stopped for time).
- **The Reduction Theorem is sound, with c₁ = 1.** The "routine general-position bookkeeping" really is routine once the shift a is applied *before* the boundary term is estimated. The per-tip excess lk(H′, Q_k) − φ_k is at most 1 at every admissible tip. A non-admissible tip costs at most #(H ∩ S_k) + 1 ≤ n − 2. The pentagon condition does imply admissibility. 0 violations in about 7,000 tip tests, and the bound 1 is attained.
- **Caveat: the test of (P) on the T > 0 polygons is nearly uninformative at these sizes.** A random choice of p_k is already admissible at all or almost all tips, with |lk(H′, W)| ≤ 4, mostly ≤ 2. The excess T is absorbed by the per-tip slack, since Σ_k e_k ≈ T with e_k ≤ 1, and that slack (n) exceeds every observed T (≤ 0.47n). So "(P) passes on T > 0 polygons" is true but says little. The content of (P) is whether lk(H′, W) stays O(n) as n grows. For random W on records, lk(H′, W) already ranges over −40…17 at n = 31.
- **Side finding (outside scope, affects brief §3 and REPLY §1):** "#(H ∩ S_k) is always odd" / "ψ_k = ½#(H ∩ S_k) ± ½" is **false**. # is even at about half of random tips (140/292 and 201/400). The correct statement is ψ_k − ½# ∈ {−½, 0, +½}: # is odd iff v_{k−1} and v_{k+2} lie on opposite sides of S_k. ψ_k = N⁻(S_k) itself holds (0 failures in 292 tips).

## 1. Definitions

- **Orientation of P_k, Q_k, W.** ∂(−Δ_k) here means the antipodal image of ∂Δ_k: the cycle (−v_k, −v_{k+1}, −q_k). P_k = (−v_k, −q_k, −v_{k+1}, p_{k+1}, p_k) traverses the two arcs through −q_k in the opposite direction, so ∂(−Δ_k) + P_k = Q_k = (−v_k, −v_{k+1}, p_{k+1}, p_k) as edge multisets. Checked edge by edge. The code's `-lk(.., [K_{k+1}, -q, K_k, W_k, W_{k+1}])` is the same orientation.
- **G_k.** G_k = S_{k−1} ∩ S_k is a great circle through ±v_k, so the short arc [p_k, −v_k] lies in G_k (for p_k ≠ ±v_k). It appears as [p_k, −v_k] in Q_k and as [−v_k, p_k] in Q_{k−1}, so these arcs cancel exactly.
- **Σ_k Q_k = −H − W.** The two minus signs mean different things: the first is the antipodal image a(H), the second is chain negation, i.e. W reversed. Write it as Σ_k Q_k = a(H) − W.
- **Edges excluded.** σ_k, φ_k, ψ_k and ι use only l ∉ {k−1, k, k+1}. These are exactly the transverse crossings: h_{k±1} meets S_k only at v_k or v_{k+1}, and h_k ⊂ S_k. No adjacent edge meets −Δ_k, because a short arc meets a great sphere once and −Δ_k is far from v_k and v_{k+1}. So σ_k = lk(H′, ∂(−Δ_k)) exactly, with no correction term (tested: `tri_ok` at every tip).
- **The winding function w_k.** On the 2-sphere S_k it is the 2-chain c with ∂c = Q_k. It is defined only up to an additive constant, since [S_k] is a cycle. "Admissible: ∃a …" is invariant under that constant, so the condition is well defined. Orientation: use the orientation of S_k in which ∂(−Δ_k) has winding +1 inside. That is the orientation in which σ_k = Σ_{c∈−Δ_k} ι_c (Theorem A's sign rule; verified per tip).
- **Range.** Q_k has 4 short arcs, so the range of w_k is at most 2. Proof: a great circle through two points crosses each short arc at most once and splits into two paths; one of them crosses Q_k at most twice. Observed maximum: 2.
- **Genericity gap (real).** [p_k, p_{k+1}] ⊂ S_k crosses h_k ⊂ S_k for an open set of choices. Then W ∩ H ≠ ∅, and lk(H, W) and lk(H, Q_k) are undefined. The dry run's code resolves this implicitly by randomly perturbing W (and −H), so its lk(H, W) values carry an unstated ±1 per such tip.
  - **Fix:** fix one small generic pushoff H′ of H and set lk(H, ·) := lk(H′, ·) everywhere, including x = lk(H′, −H).
  - The identity is then exact for all p_k. The ambiguity is at most the number of hit tips, so O(n), and harmless for an O(n) statement. Exact tests must still state the convention.

## 2. Per-step verdicts

**(a) Identity x = Σσ_k + Σ lk(H′, P_k) + lk(H′, W): PROVED.**
- lk(H′, ·) is computed as the signed count of crossings of the second cycle's edges with the cone over H′. That is additive over edges, and a reversed edge gives the opposite sign. So the edge cancellation gives the identity exactly at the combinatorial level, even before using independence of the apex.
- Ingredients:
  - Σ_k Q_k = a(H) − W;
  - lk(H′, a(H)) = x, since H and −H are disjoint and the pushoff is small;
  - σ_k = lk(H′, ∂(−Δ_k)), the per-tip sign rule. It is local, so Theorem A's crux applies tip by tip.
- Degenerate cases:
  - W meeting h_k: real, handled by the H′ convention.
  - H meeting G_k-arcs, or W passing through a crossing point: codimension 1, excluded by genericity of p_k.
  - p_k = ±v_k: excluded.

**(b) §2.1, φ_k as a maximum over step functions g: PROVED (trivial).**
- Uses φ_k = N⁺(−Δ_k) + N⁻(S_k ∖ −Δ_k), which follows from ε = ι on S⁻ and ψ_k = N⁻.
- Correction: "adding a to g changes I by a·Σι = ±a" should read "by a·Σι, with Σι ∈ {−1, 0, 1}". See the parity finding.

**(c) Reduction Theorem.** Step by step:
1. σ_k + lk(H′, P_k) = lk(H′, Q_k): **PROVED** (chain identity; tested at every tip).
2. lk(H′, Q_k) = I(H′, (w_k − a)·S_k) for *every* a, because I(H′, S_k) = 0 (a closed curve against a separating sphere). **PROVED.** The REPLY's order ("= I(H, w_k S_k) + O(1), then shift") is misleading: before the shift, the boundary term is not O(1). Shift first.
3. **Boundary term: PROVED, |E| ≤ 1, so c₁ = 1.**
   - With g = w_k − a, H′ crosses S_k at the non-adjacent points (same ι and g as H) and at most once near v_k and once near v_{k+1}.
   - The only part of Q_k that can come near h_k is [p_k, p_{k+1}], which crosses h_k at most once (true). So g(near v_k) and g(near v_{k+1}) differ by at most 1.
   - If H′ crosses near both ends, the crossings have opposite signs. So E = ±g(v_k), ±g(v_{k+1}), or ±(g(v_k) − g(v_{k+1})).
   - Under admissibility g ∈ {−1, 0} near h_k (h_k is off −Δ_k), so |E| ≤ 1. Tested: with a = w(v_k), |E| ≤ 1 at every tip (max 1).
4. "Apply §2.1 to w_k − a": **PROVED.** Admissibility makes g pointwise admissible, so Σ_c ι_c g(c) ≤ φ_k and lk(H′, Q_k) ≤ φ_k + 1.
   - Only the values of g at the crossing points and near v_k, v_{k+1} are used. A weaker, H-dependent **point admissibility** suffices.
5. Non-admissible tip: "costs at most #(H ∩ S_k)" is **slightly off but harmless.** Take a at the middle of the range (≤ 2), so |g| ≤ 1; the cost is ≤ # + 1 ≤ n − 2 < n.
6. **Pentagon condition ⇒ admissibility: PROVED.** P_k simple gives w_P ∈ {b, b+1}. The three free arcs miss the closed −Δ_k, so w_P is constant (b or b+1) on −Δ_k. Then w_Q = w_P + 1_{−Δ}, and a = b + 1 works in both cases.
7. **c₁ is absolute: c₁ = 1.** Corrected statement: if r tips are not admissible, then

   x − Σ_k φ_k(q_k) ≤ lk(H′, W) + (n − r) + r(n − 2).

## 3. Exact tests (independent code: `/home/claude/review77/work/r77.py`, `drive.py`, `wtest.py`, `parity*.py`, `lwgrow.py`)

**Independence.**
- lk: batch-67 `lk_fan` cone counter, against a perturbed H′ (not a perturbed −H or W). Q_k, P_k and W are exact integer polygons.
- σ, φ: f14 crossings.
- Winding: own exact arc-crossing count on S_k, validated against floats (3000/3000), and calibrated so that ∂(−Δ_k) has winding +1 inside.

**Results.**

| set | identity (4 random W each) | tips: σ_k = lk(H′, ∂(−Δ_k)), pentagon split | max e on admissible tips | max \|E\| | max range of w_k |
|---|---|---|---|---|---|
| rec7–13, random and min apexes | 32/32 | 3200/3200 | 1 | 1 | 2 |
| random 8–12, random and min apexes | 24/24 | 2400/2400 | 1 | 1 | 2 |
| T > 0: n = 14, 18, 22, 24 (min apexes, f16) | 16/16 | 1950/1950 | 1 | 1 | 2 |

- The T > 0 polygon at n = 30 was not run to completion; I stopped it for time.
- Non-admissible tips: max e = 2, always ≤ # + 1.
- Admissibility rates for random (p_k, p_{k+1}): point admissibility about 93–100%; region admissibility (sampled, 60+60 points) about 65–90%.
- **Whole random W on T > 0 polygons** (6 each):
  - n = 14: admissible at 14/14 tips, lk(H′, W) ∈ [−1, 3], Σe_k ∈ [3, 7], T = 6.
  - n = 18: admissible at 15–18/18, lk(H′, W) ∈ [−1, 11], T = 7.
  - n = 22: admissible at 20–22/22, lk(H′, W) ∈ [−4, 0], Σe_k ∈ [9, 13], T = 9.
  - Σe_k + lk(H′, W) = T in every case.
- **Counterexample search** for the per-tip bound: none possible above 1 (it is proved). The bound 1 is attained.
- Random W on records, lk(H′, W): n = 21: −27…11; n = 25: −3…16; n = 31: −40…17.
- Parity of # (non-adjacent crossings): even at 140/292 and 201/400 random tips; ψ_k = N⁻ at 292/292.

## 4. Verdict and recommendations

**(P) ⇒ (L\*\*) is sound**, with c\* = c + 1 when all tips are admissible, under these conditions:
- lk is taken against a fixed pushoff H′, or W is required to miss H;
- the shift a is applied before the boundary term is estimated;
- "≤ #(H ∩ S_k)" for a bad tip is read as "≤ # + 1".

The phrase "modulo routine general-position bookkeeping" hides exactly one non-generic-looking but generic event, W ∩ h_k ≠ ∅. Under the H′ convention it is handled completely.

For round 15:
1. **Present the identity as PROVED**, stated as x = Σ_k lk(H′, Q_k) + lk(H′, W) with H′ a fixed pushoff. Write Σ_k Q_k = a(H) − W. Remark that W ∩ H ≠ ∅ is an open condition.
2. **Present the Reduction Theorem as PROVED with c₁ = 1**, including the one-paragraph boundary-term argument (the shift first, |E| ≤ 1). Use the weakest hypothesis, point admissibility; region admissibility and the pentagon condition are clean sufficient conditions.
3. **Present (P) as a GUESS and as a second route, not the lead** (in line with the user's instruction). Say plainly that admissibility is nearly free for random p_k. The whole content of (P) is lk(H′, W) = O(n). The T > 0 tests pass only because the per-tip slack (≤ 1 each) already exceeds T at n ≤ 30. They are not evidence for (P) at large n. Also note the identity Σ_k e_k + lk(H′, W) = T: (P) is equivalent to finding W with Σ_k(−e_k) ≤ cn − T, i.e. tips that are nearly tight on average.
4. **Fix the parity claim** in brief §3 and Theorem B's remark: ψ_k − ½#(H ∩ S_k) ∈ {−½, 0, ½}, not ±½.
