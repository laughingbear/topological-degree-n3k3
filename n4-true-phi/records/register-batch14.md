# Batch 14 cold review — outcome register (P390–P397; 2026-12-11, 23:30 PT, Opus 5.5)

This register wins over the P390–P397 records. Report: `math-lab/REPORT-batch14-referee-2026-12-11.md` (a405161b…; the copy attached in chat, 1dc4c4c0…, is an earlier draft that differs only in "Suggested next path"). Referee code: `math-lab/referee-batch14-2026-12-11.zip` (84656c7e…), unpacked in `math-lab/referee-batch14/`. Package reviewed: `batch14-review-2026-12-11-pkg.zip` (f68228bf…).

## 0. Headline: the route is dead as stated
- **Real path at k = 9 (N = 20, 3-decimal coordinates) with exact game = +1** (`referee-batch14/…/certificates/kill_k9_game1_3dec.json`, 9 distinct sign vectors). Exact rational signs (min |det| 9.4·10⁻⁴); our own kill-check pipeline (walk392.exact_signs → face385 → reviewed game_dp) gives game 1, U0 3; also own DP, MILP, reversal. The preregistered P391 decision rule fires: **"game ≤ 0 for every generic path" is FALSE.**
- **Conjecture P is FALSE** for the same path: parity LP Φ_P ≥ 82 = k² + 1, an exact rational feasible η (`lp_cert.py`). Our statement of P (Addendum 30, Fix 30-6: "the LP with the 4-term relations of the parity faces only has value ≤ k²", every generic planar path of N = 2k + 2 vectors) has no further hypothesis, so the counterexample applies. Proposition R holds with equality: Φ_P = k² + game.
- Every game-1 certificate has an **interior port-free B3** (a hexagram pair) at (5,8) or (4,8). The census never has one; the kill is not path-like in that sense.
- Neither result refutes R1\* or the constant 1/8 (the chain runs one way). See §4.
- **Smaller kill, ours (P398, 23:29 PT): k = 6 (N = 14, V = 15).** census#12610 (real, wave1 realA) with its first two vectors replaced by a prefix found in the P398 search gives exact game +1, U0 1, and **Φ_P = 37 > 36** with an exact feasible η (referee's `lp_cert.py`; `math-lab/p398/out/kill398_k6.json`, `lpcert398_k6.log`, once archived). Its isolated B3 are (1,3), (1,4), (1,5), all in row 1 with Xup on the cycle, and there is **no interior hexagram**. So the interior block type is not needed for a kill. The mechanism is the P398 one: the prefix creates row-1 B3 blocks.
- On that path U = 37, so the LP optimum sets η = ι on every crossing pair. The best strict margin for that sign pattern over heights is 0, so it is not realisable, and **Φ_true ≤ 35 < 36**: R1\* holds on this path, and only the relaxations fail. This is a floating-point LP; an exact Farkas certificate is still to do.
- **Published Addenda 30 and 31 state P and "game ≤ 0" as open conjectures.** They need an update or erratum (Bear's go; after the Φ_true question of §4 is settled).

## 1. PROVED (safe as lemmas)
- **Theorem 1 (reversal).** The proof is correct. For publication, add three things: the full name map (blocks ab ↔ a1b1, ab1 and a1b fixed, Xlo ↔ Yup, Xup ↔ Ylo; windows a3 ↔ b4, a4 and b3 fixed, Sl ↔ Su, Xup ↔ Ylo); the line μ′_{k+1−s} = 1 − μ_s ⇒ (sl, su) ↦ (su, sl); and the 2-line crossing argument (Cramer tuple reverses up to ε). P397 is then not needed.
- **Lemma 2 (peeling) as an inequality.** The proof is correct. Add the step: a facet of a row-1 face avoiding labels 0 and 1 is the complement of {0, 1}, so it is X(1,t) or S(2).
- **Exact boundary form (referee).** game(P) = min over μ₂ ∈ {0,1} and x ∈ {0,1}^T of [R₁(x, μ₂) + Γ(P′; x, μ₂)], with T = {t : X(1,t) crossing}. Γ is P′'s game with the Xup port of B′(1,t−1) (W′(1) for t = 3) priced iff x_t = 1, and W′(1)'s Sl weight set to μ₂. Checked on 14,981 + 60 states.
- **Structural lemma (referee).** A port is partnerless iff it is Xup in row 1 or Ylo in column k. Hence an isolated B3 with a port on its cycle lies in row 1, column k or the corner; only port-free c = 3 blocks (hexagram pairs) can be interior.
- **Table parity law.** BT ≡ BT(∅) + |π| (mod 2), except B2 with all four ports priced. WT ≡ WT(∅,0,0) + |π| + [Sl ∉ cycle]·sl + [Su ∉ cycle]·su, except exception windows with both ports priced **and sl = su = 1** (refines the batch-13 parity rule). Hence cost(L) ≡ π(P) + #odd faces(L).

## 2. REFUTED or overstated
- Lemma 2's "gap 0 or 2": **false as a general statement.** Gaps 4 and 6 occur on real paths (77 real k = 4 census states; P392 'top' lists; P393). The gap is even on all data, but that is **not proved**.
- 6b (min of the two peel bounds ≤ 0) and "first-end bound ≤ 0 everywhere": false (k = 9 kill; census#12383, #12749; P393 s412 top24/25).
- Lemma 2⁺ as CLAIMS stated it (μ₂ = 1 fixed): **false** (real census#2657, #2660: game −2, formula 0). Corrected form in §1.
- Cross law X: holds on all data **and on the kill** (slack 3, 3). It ignores interior B3, so it cannot be the realisability input for game ≤ 0.
- P390 1b (row-1 law): implied by (L_iso), so trivial.

## 3. Corrections (numbers and wording)
- E1 P391 steps 369,246 (not 371,246). E2 P391 exact on 99.5 % (not 98.7 %). E3 P391b exact on 98.6 % (not 97 %). E4 fresh-extension ranges quote only the top four bins (true ranges P391b −28..−8 / −45..−21 / −62..−39; P392 −30..−11 / −35..−9; P393 −37..−12). E5 CLAIMS 2a "all exact" wrong: P391b 4,341 bound steps, P392 72,258; only P393 all exact (the bound was ≤ 0 whenever used, so "no step > 0" stands). E6 P392 k = 9 bound share 2.0–4.7 % per walk. E7 gap 0/2 (§2). E8 CLAIMS 1c: (1,7) is the corner. E9 P393 stored game-0 states: 50 coordinate sets = **40 distinct sign vectors** (k = 8: 17; k = 9: 8). E10 Lemma 2⁺ (§2).
- Process: the batch-13 part-B CHECK had prereg and result in the same minute, so it was not really preregistered. P392 stage 2 "NOT SHOWN" should read FAILED. P395's sample choices (k ≥ 5, 'best' only) produced the overgeneralised readings.
- Confirmed unchanged: P390 1a, 1c; 5a, 5b (on data), 5c (U-a via shipped values only), 5d; 6a; 6c (stronger: also with μ free, 108 real states); every stored walk state recomputed (886 entries, 697 sign vectors, none > 0).

## 4. Open question that decides the plan: Φ_true on the kill
R1\* needs Φ_true = max over heights of Σ ι·sign(α·h) (2D model), not Φ_P.
- **P399 (ours, read after Bear moved on without it; descriptive) and Duet's `truephi` (claude/results/topdeg-wayforward-2026-12-12-code/core.py) use the same MILP:** heights in [−1, 1]^N, a margin δ, rows normalised. P399 gives exact-verified lower bounds:
  - kill cert 0: Φ_true ≥ **42** (δ = 10⁻⁴) and **≥ 44** (δ = 10⁻⁶), against k² = 81 and Φ_P = 82;
  - controls: census#3968 and #3970 (Φ_P = 36): 20 / 20; census#3454 (Φ_P = 35): **21 → 23** as δ shrinks; census#0 (Φ_P = 14): 10.
- **Caution:** the value grows as δ shrinks, and it sits far below Φ_P even on LP-tight states. Thin height cells are cut off; the hierarchical-heights theorem says extremal heights are multi-scale, and this MILP cannot represent them. So **these numbers are lower bounds only. Do not read "Φ_true ≈ 44 ≪ 81" as R1\* having slack** until the method passes a positive control on a path with known Φ_true = k², such as a Theorem C (deg = D) map. A scale-free formulation is needed: shrink δ until stable, or search cells exactly.
- This caution applies to Duet's write-up too, if it uses `truephi` as an estimate of Φ_true.

## 5. Next
0. Exact Farkas certificate that η = ι is not realisable on the k = 6 kill (it is a single sign pattern, so this is an exact LP-infeasibility proof). If it holds, the k = 6 path is a clean example: **P and game ≤ 0 fail, R1\* holds.**
1. Positive control for Φ_true (Theorem C path, k = 3–9, where x_v = k² is known), then the δ → 0 or exact-cell version, on the k = 9 kill.
2. P400 (running): how large the exact game can get at k = 9, 10, 11 (growth of the excess).
3. Plan doc: `claude/next-direction-after-P-counterexample-2026-12-11.md`. The constant 1/8 needs only an excess of o(k²); beating 1/6 needs x_v ≤ (4/3 − δ)k².
