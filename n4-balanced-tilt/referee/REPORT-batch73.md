# Batch 73 cold review: Fable round 11 (P585), "trading the Y-term for a shadow term"

Referee's own exact integer code is in `work/` (`t73lib.py`, `t73a.py`, `run_*.py`, `cert73.py`, `lp73.py`, `nlp73.py`, `sideid.py`, `g2anti.py`). Logs are in `work/*.log`. Nothing was posted, committed or emailed.

## 0. Bottom line

- **Yes, round 11 improves the constant. κ ≤ 139/1024 ≈ 0.135742**, down from 23/168 ≈ 0.136905 (a gain of 25/21504 ≈ 0.00116). The new constant is proved for every V via Theorem 41.1.
- The improvement comes only from **Theorem S** (H-form), applied to the two half-polygons in place of Corollary 45.5. This is the Y-term replacement that the brief proposed.
- Theorem T (Γ-form), T-b and T-c, the lune identity and GUESS 1 contribute **nothing** to κ.
- Every proof in §1–§3 checks: **PROVED**, with no gap. Exact tests on about 17.6k instances found 0 failures.
- 7/52 (C = 2) still needs the pure O(n) form. That form is still open.

## 1. Translation into our notation (important)

Fable's "μ_j(K) = #(K∩S_j)" is a **crossing count of K**. It is not our μ_j = min(A_j, B_j).
- **Theorem T with K = −Γ.** Here #(−Γ∩P_j) = A_j + O(1). So T-b reads |x| ≤ ½ΣA_j + m² + 2V ≈ **a + m²**, and T-c reads |x| ≤ a + ¼A_min² + O(V) ≤ a + a²/V² (normalised).
- **Fable's remark "≤ b + b²/V² if your b is ½Σμ" is a misreading.** The right-hand side is in terms of a, not b.
- **Theorem S with H = Γ_ev (or Γ_od, or Γ⁽²⁾ for V odd) and K = −H.** Here S_j = P_j and β_j(K) = β_j + O(1). These are exactly our β_j (≤ μ_j), so Theorem S translates directly.

## 2. Verdicts

| Claim | Verdict | Notes |
|---|---|---|
| Lemma S0 (K = K̃₊ + K̃₋ − Λ̃, E_Σ, \|E_Σ\| ≤ m·r, crossing counts with o_j^±) | **PROVED** | See the proof notes below. Sign fixed by test: with s_z = +1 for H entering B₊ and ω the winding of Λ = x₁y₁x₂y₂… in the orientation det(u, v, n_Σ, ·), the code finds lk(H,K) − lk(H,K̃₊) − lk(H,K̃₋) = +E. That is Fable's formula with E_Fable = −E_ours; the bounds are unaffected. The check gives ratio exactly 1 on every instance with E ≠ 0. |
| Theorem T (sector chain) | **PROVED** | The sectors telescope (A_j − B_{j+1} = e_j, and the entry and exit sectors close the run). The rest of Γ bounds in the closed opposite ball, which K̃₊ misses. |W_j·K̃₊| ≤ ½#(K̃₊∩P_j) by alternation. One sphere Σ is used for both K̃₊ and K̃₋, and for both sides' chains (as in the code). |
| T-a, T-b, T-c | **PROVED** (as translated in §1) | The K = −Γ bookkeeping is +O(1) per plane, i.e. +O(V). **Useless for κ**: at the old and the new LP optimum x < a, so x ≤ a + m² is slack. |
| Global lune identity ∂ΣL_j = Γ − aΓ | **PROVED, not new** | L_j = S_j⁺ minus the hemisphere of P_j bounded by C_{j−1}. So ∂ΣL_j = ∂ΣS⁺ − ΣC_j = (2Γ − Γ̃) − (Γ + aΓ − Γ̃). This is Lemma 44.1 (first minus third identity), and the single-lune form of Lemma 43.6 (½ΣW_j). |
| Theorem S | **PROVED** | See the proof notes below. |
| S-a | **PROVED** | Also: by the same proof with r = 0, **S-a holds whenever K, rather than H, lies in an open hemisphere**. A counterexample to GUESS 2 needs neither H nor K hemispherical. |
| S-b: \|x(H)\| ≤ ½Σβ_j + 3m² + O(n); with Σ a tilt of the best S_j, ≤ ½Σβ_j + ¾β_min² + O(n) | **PROVED** | K = −H perturbed gives β_j(K) ≤ β_j + t. Under a tilt of P_{j*}, #(H∩Σ) ≤ β_{j*} + 3. The perturbation must be ≪ the tilt; then r = m. So 3mr ≤ ¾(β+3)² = ¾β² + O(V). |
| Y ≤ min(½nβ_min, ¾β_min²) | **PROVED** | The first term is Corollary 45.5, the second is S-b. |
| §4(b): "W_j gives x ≤ ½Σμ + m², the C = 1 shape for x" | **Correct but misleading** | In our notation it is x ≤ a + m², so not the C = 1 shape. The pentagon/x₂ problem is untouched. |
| §5 side identity | **PROVED up to a sign choice; not used** | ∂ΣT_j = H − H⁽¹⁾ needs signs q′_j with {q′_{j−1}, h_j, q′_j} in an open half of G_j for every j; otherwise multiples of G_j appear. Such a choice exists greedily at every vertex but one. Exactly (sideid.py), it existed in 353/353 random cases. Weaker than S anyway. |
| GUESS 1 (favourable sign of E or \|E\| = O(V)) | **Unfalsified; useless for κ** | Translated, it gives x ≤ a + O(V). |
| GUESS 2 (exact \|lk(H,K)\| ≤ ½Σβ_j(K) for all K) | **Unfalsified** | Tests in §4. |

**Proof notes.**
- *Lemma S0.* The identity is a cycle identity. H meets the collar of Σ only near the points H∩Σ, which miss Λ, so the pushes do not matter. For |E_Σ| ≤ m·r, pair the + and − points of H∩Σ (m of each). For two points of Σ, the great circle through them meets the 2r short edges of Λ at most 2r times, so one of its two arcs between the points crosses Λ at most r times; hence osc ω ≤ r. A short g_i crosses C_j at most once, exactly when κ′_i crosses S_j an odd number of times.
- *Theorem S.*
  - The rays ρ_j ⊂ G_j point away from q_j. Two consecutive rays can only meet at q_j ∉ ρ_j, and e_j meets G_j, G_{j+1} only at its endpoints. So each Q_j^± is a disc.
  - The ρ's telescope, and the chain in closed B₊ has boundary H∩B₊ plus a curve on Σ.
  - Interior edges cost ½(β⁺ + o⁻) ≤ ½β_j. The 2m crossing edges cost an extra ½(o⁺ + o⁻) ≤ min(½β_j, r). Hence |lk + E_F| ≤ ½Σβ_j + Σ_{J_Σ} min(½β_j, r) and |lk| ≤ ½Σβ_j + 3mr.
  - Remark: ρ_j is exactly Lemma Q's arc γ_j with S₀ = Σ. Theorem S is Lemma Q cut along Σ, with the S₀-disc Y₀ replaced by the shadow term.

## 3. Tests (exact integers; 0 failures)

| Test | What was checked | Instances |
|---|---|---|
| (1) Lune identity | lk(Γ,K) − lk(Γ,−K) = K·ΣL_j, random Γ, K | 60 |
| (2) Random H, K, Σ (T and S) | S0 identity; the T and S chains rebuilt as exact fans, with ΣW_j·K̃_± = lk(Γ,K̃_±) and ΣQ_j^±·K̃_± = lk(H,K̃_±); per-chain alternation bounds; #(K̃₊∩S_j) ≤ β_j⁺ + min(β_j⁻, r); \|lk+E\| ≤ refined bound ≤ stated bound; \|E\| ≤ m·r | 6684 |
| (5) Collection, 7 seeds | 238 polygons (random V = 6..20, records, screws, doubled records, stored optima of batches 69–70) and 19 large ones (records up to V = 41, even screws up to V = 40, doubled records, batch-71 climb optima) | T with K = −Γ: 4424; S on halves / Γ⁽²⁾ with K = −H: 6539 |

Results on the collection:
- Σ was random, or a tilt of the best P_m, or a tilt of a random P_m.
- Largest excesses:
  - \|lk + E\| − bound: 0 (S) and −4 (T);
  - S-b \|x(H)\| − (½Σβ_j(K) + 3m²): −4;
  - T-b \|x\| − (½ΣA + m²): −2.
- The Y-free GUESS \|x(H)\| − ½Σβ_j(K) is at most −1 on the small collection and −9 on the big one.
- Both bounds are attained (excess 0) on the random tests.

(6) Records and doubled records (`run_6.log` output in this report):
- **Torus records V = 9, 21.** Over 150 random Σ plus tilts of every P_j, the smallest #(Γ∩Σ) found was V − 3, consistent with Proposition 44.8's s ≈ V − 3. μ ≡ 0. E_Σ ranges over [−88, 13] at V = 21, and its sign is favourable for 0.6–0.85 of the Σ.
- **Doubled records (V = 18, 22).** μ_min/V ≈ 0.28–0.32, min #(Γ∩Σ) = 6–8 and β_min(ev) = 5–7.
- **Even screws.** μ_min/V = 1/(V/2).

(4) The sign of E_Σ is fixed as in §2 (ratio res/E = 1 on every instance).

## 4. GUESS 2 attempts (exact)

| Attempt | Result |
|---|---|
| Hill climbs on K, H in an open hemisphere (S-a; 234 runs) | Minimum of Σc_j − 2\|lk\| with lk ≠ 0 was 2. Never negative. |
| Hill climbs on K, H in an open hemisphere (T-a; 240 runs) | Same: minimum 2, never negative. |
| Unrestricted H and K, also moving H (G2 climb; 440 runs) | Minimum 0 (equality, at \|lk\| = 1). Never negative. |
| K = −H with random spheres through the edges (52,045 cases) | Largest \|x(H)\| − ½Σc_j was −1. |

## 5. The new constant

**Rows used** (V even; V odd is weaker, with x₂ ≤ Σμ + 1.5μ_min² + O(V)).
- Theorem S on Γ_ev with Σ a tilt of P_{j*}, where j* is the odd j minimising β_j(Γ_ev); the same for Γ_od.
- This gives |σ| ≤ ½Σμ + ¾(min_odd μ)² + ¾(min_even μ)² + O(V).
- With min_odd μ ≤ 2s_o/V, s_o + s_e = Σμ ≤ ΣB = 2b, and s_o² + s_e² ≤ (Σμ)²:

  |σ| ≤ ½Σμ + 12b²/V² + O(V), hence **|x₂| ≤ |σ| + |m∥| ≤ 2b + 12b²/V² + O(V)**.

  For b > V²/12 one keeps the old Y-term instead: x₂ ≤ 3b.

**Two-line proof of κ ≤ 139/1024.** Mirror so that x ≥ 0, and use a ≤ V²/2 − b.
- (i) Theorem 44.5's proof gives 8x ≤ N₀ + 3.5a + b, so **x ≤ 9V²/32 − 5b/16** + O(V).
- (ii) Proposition 45.1 and the row above give 2x ≤ a + x₂, so **x ≤ V²/4 + b/2 + 6b²/V²** + O(V).
- (i) decreases in b and (ii) increases. They meet where 192β² + 26β − 1 = 0, with β = b/V², i.e. at **b = V²/32**. Both then equal **139/512·V²**.
- So **x ≤ (139/512)V² + O(V)**, κ ≤ 139/1024 ≈ 0.1357422, and |deg| ≤ (139/1024)V² for every V by Theorem 41.1.

**Certificate** (`cert73.py`, `cert73.log`).
- Full leading-order LP of Theorem 45.7: Addendum 44's (I) (with the full-(I) row), (II) and (III); a + b ≤ ½; |x₂ − 2x| ≤ a; |x₂| ≤ 2b + q(b), with q(b) = min(b, 12b²).
- b ∈ [0, ½] was cut into 386 intervals. On each interval an exact rational dual certificate y ≥ 0 with yA = e_x was checked in Fractions.
- Its bound U(b) = c₀ + c₁b + c₂q(b) has c₂ ≥ 0, so U is convex in b on each interval and its maximum is at an endpoint.
- **The rigorous maximum is exactly 139/512, at b = 1/32.** So the full Addendum-44 LP adds nothing beyond the two lines above.
- Primal point: a = 15/32, b = 1/32.

**Other candidate rows tried (box branch and bound, `lp73.py`, `nlp73.py`). None moves the optimum below 139/512.**
- T-b (x ≤ a + a²): no change, since x < a.
- Theorem T with K = −Γ⁽²⁾: x₂ ≤ Σμ + ½·min_m A_mμ_m ≤ 2b + min(b, 2ab). Mine; valid, but weaker than S at the optimum.
- Theorem T with K = Γ̃: |z| ≤ 2b + ½min A_mB_m ≤ 2b + 2ab. Mine; on its own it shaves 23/84 to about 0.27367, but it is not active after S.
- Theorem T with H = Γ̃ (whose vertex spheres are again the P_j): |w̃| ≤ 4b + 4b².

## 6. What next

1. **Write up κ ≤ 139/1024** as an addendum or a fix to Addendum 45.
   - Theorem S plus the two lines of §5; credit Fable round 11 for Theorem S and Lemma S0.
   - Explicit O(V) constant (rough, mine): about 6.5V + 14 in x₂.
   - It needs its own writing-up pass. In particular, state the K = −H perturbation as ≪ the tilt of Σ.
2. **Cheaper gains inside the same method:**
   - Balance: s_o² + s_e² ≤ M²/2 would give 2b + 6b², i.e. κ ≈ 0.13529.
   - Any sphere with #(H∩Σ) = o(V) on the extremal profile.
   - Better control of E_Σ than m·r. On data E is far below m·r.
3. **Next targets:**
   - C = 2 (7/52 ≈ 0.13462) needs the pure O(n) form, or a Σ meeting each half O(√V) times.
   - 1/8 still needs the merged pentagon or (Z″).

GUESS 2 stays unfalsified. The climbs are weak: they find only \|lk\| ≤ 1 configurations.
