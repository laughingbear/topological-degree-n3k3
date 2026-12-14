# P442 — the C_max step at the lifting level: the step transfers, the core case does NOT close by a local lemma, but C_max itself is checked exhaustively by SAT for N ≤ 13 and Φ ≤ B(n) for N ≤ 14 (2026-12-14, 06:18–08:05 PT by the clock tool, Fable 5.2 for Bear)

**Status: UNREVIEWED. Nothing here has been cold-reviewed.** Brief: `math-lab/BRIEF-P442-Cmax-core-2026-12-14.md`. Prereg: `math-lab/g1arch/prereg11.txt`, P442 at 06:24 PT, NOTES 1–6 (copies `math-lab/p442/prereg-P442-excerpt.txt`, `note1.txt` …). Code, logs, command lines: `math-lab/p442/` (`jobs442.cmd`, `logs/`, `logs/digest.txt`, `out/`). Every number below is copied from `logs/digest.txt` or the named log.

- **Where it ran:** Fable's cloud container (2 cores) through the Claude Science run tool. Bear's PC was used for file copies only (the 69 masks were read out of `p436/*_cubes.tar.gz` there). The Instabox was not touched.
- **Solvers:** python-sat 1.9.dev27 (cadical153, glucose4, minisat22); drat-trim built from GitHub commit 2e3b2dc.
- **Level:** everything is at the lifting (oriented-matroid) level. Φ, ℓ_L, ℓ_R are maxima over liftings of the sum of lifted signs over all crossing sets, over those with S[0] ≤ 1, and over those with S[3] ≥ n − 1 (the conventions of `p439lib` / `p441walk`). x_e = ℓ_e − (n − 2); c = number of crossing corner pairs; κ = c for c ≤ 3 and 2 for c = 4; B = B(n) = ⌊(n − 1)²/4⌋; τ = B + n − 2.
- **Post-hoc:** only T1, T2a–T2e and T3 were preregistered. PH1–PH8 were designed after seeing results and are labelled in NOTES 1–3; what ran before its label is listed in §7.

## 0. Headline

1. **T1: the step transfers to the lifting level, every ingredient.** Restriction, Lemma E, step 1 and the corner block all hold for liftings (by hand, §1; 0 failures on 312 chirotopes; the block is OM6-03). One new remark: the loss in Lemma E is always **even**.
2. **T2: the core case is not closed, and it cannot be closed by one local lemma of the kind the brief suggested.** Two different things supply the missing unit, already at N = 9 (§2):
   - on the 69, the minor is tight and Lemma E loses 2 (Φ = 9 < 5 + 6);
   - on a core-case chirotope that is **tight for C_max** (found here), Lemma E is tight and the unit is slack of the minor that C_max(N − 2) does not see (Φ(γ_R) = 5 < B(6) = 6).
   The closed-form strengthening (CL) is false at N = 9. A gadget on a consecutive window at the heavy end lies inside γ_R once N ≥ 11, so it is already paid for by C_max(N − 2).
3. **New tool: C_max(N) as one SAT question over all chirotopes** (chirotope free, liftings sharing it, cardinality on the sums). It answers in seconds what the LP-level count needs days for.
   - **C_max holds at the lifting level for every N ≤ 13** (all queries UNSAT). For N ≤ 12 every query is also UNSAT in a second, separately written encoding with a **DRAT proof checked by drat-trim**; at N = 13 that is done for QB and 7 of the 9 heavy-end queries (the two hardest have the first encoding only).
   - **Φ_OM ≤ B(n) for every chirotope at N = 13 (B = 30) and N = 14 (B = 36)**, both with checked DRAT proofs. The N = 14 statement is the lifting form of R1\* at k = 6. QB at N = 15 (B = 42) ran 45 CPU-minutes without a verdict and was stopped.
   - Positive controls: lowering the threshold by one gives SAT with a directly checked model at N = 8…14, so the encoding is not vacuous.
4. **T3 is replaced by the exhaustive answer:** there is no lifting-level C_max violator at N = 11, 12 or 13, in the core case or outside it. No real-height decision was needed.
5. **C_max is sharp at the heavy end** at odd N: at N = 11 there are chirotopes with (Φ, ℓ_L) = (19, 9), (18, 10), (17, 11), i.e. Φ + ℓ_L = τ for x_L = 1, 2, 3 (§4). At even N the heavy end has one unit to spare.
6. **Not done:** a proof of the step for all N; the heavy-end half of C_max(14); QB at N = 16.

## 1. T1 — the step at the lifting level

A lifting of χ is a uniform rank-4 chirotope X on the labels plus ∞ with X(a, b, c, ∞) = χ(a, b, c). The term of a crossing set S is X(S).

**(i) Restriction.** For a label set A, X restricted to A ∪ {∞} satisfies every 3-term Grassmann–Plücker relation (they are among those of X) and contracts to χ|_A. So it is a lifting of χ|_A. Whether a pair crosses depends only on χ on its four labels. Hence the crossing sets of the path on labels 0…n − 2 are exactly the crossing sets of γ inside those labels.

**(ii) Lemma E.** The crossing sets of γ split into those of γ_R and the right band. For an optimal X: Φ(γ) = (sum inside) + (sum on the band) ≤ Φ(γ_R) + ℓ_R(γ). Mirror: Φ(γ) ≤ Φ(γ_L) + ℓ_L(γ).

**(iii) Step 1.** The left band of γ is the left band of γ_R plus the crossing corner pairs. For an X optimal for ℓ_L(γ): ℓ_L(γ) ≤ ℓ_L(γ_R) + (sum over the crossing corner pairs) ≤ ℓ_L(γ_R) + κ. For c = 4 this uses the block: when the four corner dominoes all cross, no lifting has all four at +.
- T1c (`logs/t1c_block.log`): the joint instance (chirotope free on 6 labels, the four dominoes crossing and +) is UNSAT with three solvers; dropping any one + gives SAT with a model that passes the direct GP check; 60 chirotopes (χ(012) = +) have the four crossing, and brute force over all 2¹⁵ lifted sign vectors on the first 40 gives corner sum max 2 on each. This is OM6-03 of P438 (confirmed in batch 24).

**(iv) Steps 2–3 and the core case** are the same algebra as P433 §2.3, now with integers:
- Φ(γ) ≤ B + x_R − (x_L + 2 − κ)⁺, and the mirror.
- Φ ≤ B can fail only if κ = 3 and x_L = x_R ≥ 1.
- The heavy end L (x_L ≥ 1) is closed if x_R ≤ 2 − κ or x_R ≥ 2x_L + κ − 2. **Core case: 2 − κ < x_R < 2x_L + κ − 2.**

**(v) Parity (new, by hand).** Every term is ±1, so for every lifting the sum over a set of crossing pairs has the parity of their number. Hence Φ ≡ U, ℓ_e ≡ a_e (mod 2), and since U(γ) = U(γ_R) + a_R, **the Lemma-E loss Φ(γ_R) + ℓ_R(γ) − Φ(γ) is even**. The step-1 loss ℓ_L(γ_R) + c − ℓ_L(γ) is even too.

**T1b** (`logs/t1b_step.log`, `out/t1b.jsonl`): exact maxima (RC2) on 312 chirotopes (13 at N = 8, 103 at N = 9, 196 at N = 10: P441's starts, the family, and GP-preserving flips from them): step 1, Lemma E and both mirrors hold on all, **0 failures**. 4 of them are in the core case; 6 have C_max margin 0; none is above 0.

**Nothing fails in the transfer.**

## 2. T2 — why the core case does not close

### 2.1 The 69 at the lifting level (`logs/anat69.log`)
All 69 have the same numbers: U = 11, a_L = 8, **Φ = 9, ℓ_L = 8, ℓ_R = 6**, c = 3 (so x_L = 2, x_R = 0, κ = 3). The minor γ_R has (U, Φ, ℓ_L) = (5, 5, 5): tight for C_max(7). The step gives Φ ≤ 11; C_max needs Φ ≤ 10; the truth is 9.
- So the unit is lost **inside Lemma E**: no lifting is optimal on γ_R and on the right band at once (5 + 6 = 11, but Φ = 9; the loss is 2, as parity demands).
- **(CL) is false:** Φ(γ_R) + ℓ_L(γ_R) + ℓ_R(γ) + κ = 5 + 5 + 6 + 3 = 19 > τ = 18. (CL) would have given the step outright; it fails on all 69.

### 2.2 A second mechanism: a tight core-case chirotope (`logs/core_N9.log`, `logs/anat_core_N9.log`)
`0xd4b6973a4b4669b3a30ca` (N = 9): corner pairs (1,7), (1,8), (2,8) cross and (2,7) does not; U = 11, **Φ = 11, ℓ_L = 7, ℓ_R = 6**, so x = (1, 0), κ = 3: core case, and Φ + ℓ_L = 18 = τ: **C_max holds with equality.**
- Its minor γ_R has (U, Φ, ℓ_L, ℓ_R) = (5, 5, 4, 3). Lemma E is tight here: 5 + 6 = 11 = Φ.
- The step's bound is 12, because C_max(7) only says Φ(γ_R) ≤ B(6) − (x_L + 2 − κ)⁺ = 6. The unit that makes C_max true is that this minor has Φ = 5, not 6; nothing in C_max(N − 2) says so (its own ends are not heavy).

So already at N = 9 the missing unit comes from **two different places** (a joint loss in Lemma E, or unexplained slack of the minor), and in the second case C_max has no room at all. A single lemma of the form "in the core case, save one in Lemma E" is false; a single lemma "in the core case the minor has slack" is false on the 69.

### 2.3 Where a window gadget can and cannot help (by hand)
- Splitting at R, a gadget on consecutive labels inside 0…n − 2 lowers Φ(γ_R), and that is already inside the hypothesis C_max(N − 2). The P438 window {0,…,7} works for the 69 only because at N = 9 it reaches the right band (it contains the band pairs (1,7), (3,7) and the non-crossing (2,7) or the pair (1,5)). For N ≥ 11 an 8-label window at the left end lies inside γ_R.
- Splitting at L, a left window does couple the band with the inside, and by parity each such coupling saves 2. But there the step's deficit is 2x_L − (x_R + 2 − κ)⁺ (4 on the 69), not 1.
- What would be needed is a rule that couples **rows 1, 2 with columns n − 1, n** (label sets {0, 1, 2, …} ∪ {…, n − 2, n − 1, n}), or knowledge of which minors can be extended with a heavy end. Neither is a statement on a fixed number of consecutive labels.

### 2.4 The core case, size by size (`core442.py`, `logs/core_N9.log`, `core_N10.log`, `core_N11.log`)
For each of the 16 corner patterns and all thresholds ℓ_L ≥ a ≥ n − 1, ℓ_R ≥ b ≥ n + 1 − κ (every core-case chirotope, or its mirror, is in one of these cells): max Φ by SAT, and the model's exact numbers.

| N | lifting-feasible cells | by c | largest (max Φ − C_max bound) | step deficit on the models |
|---|---|---|---|---|
| 9 | 6 | c = 3: 6 | **0** (one tight chirotope, §2.2) | 1 (five cells), 2 (one) |
| 10 | 17 | c = 2: 5, c = 3: 11, c = 4: 1 | −1 | 1 (13), 2 (4) |
| 11 | 31 | c = 2: 14, c = 3: 14, c = 4: 3 | −1 | 1 (25), 2 (6) |

- **Smallest open configuration:** N = 9, κ = 3 (corner pairs (1,7), (1,8), (2,8)), x_L = 1, x_R = 0: step bound 12, C_max bound 11, true maximum 11.
- The largest deficit met is 2 (cells with x_L = x_R = 1 or (1,2), κ = 3). Cells with both ends heavy exist (x = (1,1) at N = 9, 10, 11; (2,1) and (1,2) at N = 11), all with margin ≤ −1; (2,2) and (3,1) are not lifting-feasible at N = 11.
- At N = 9 no cell with c ≤ 2 or c = 4 is feasible; from N = 10 on κ = 2 cells occur.

**Verdict on T2: not closed.** The prediction "closed in this session, 3 %" was right to be low.

## 3. C_max as a SAT question over all chirotopes (T2e, PH1, PH2, PH6, PH8)

### 3.1 The encoding (`p442lib.Joint`, `cmaxsat.py`)
- One variable per triple (χ) and, per lifting, one per 4-set of labels; all rank-4 3-term GP relations (those through ∞ are the rank-3 relations of χ), with shared product variables; χ(012) = + (the global negation is a symmetry).
- Crossing selector per pair (the `own_om.crossing_sets` rule). For a lifting and a pair, P = cross ∧ +, Q = ¬cross ∨ +, so the term is P + Q − 1. "Sum ≥ k over m pairs" is "at least k + m of the 2m literals" (totalizer). Implied crossing-count clauses are added.
- Queries: **QB**: one lifting with X ≥ B + 1. **QL a**: one lifting with L ≥ a and another with X ≥ τ + 1 − a, for a = n − 1, …, 2n − 5. All UNSAT ⇔ C_max(N) at the left end and Φ ≤ B; the right end is the mirror image.
- The CNF contains every uniform rank-3 chirotope and every lifting (3-term GP only: a superset, the safe direction for UNSAT). Real generic heights give liftings (batch 23 §3, batch 24 3e).

### 3.2 Validation (`logs/t2a_validate.log`)
- Chirotopes with χ(012) = +: 192 at N = 5 and 11,904 at N = 6 (half of 384 and 23,808).
- Liftings at m = 6 with χ fixed: 144/148/144/148/148, equal to `own_om.Enc` on five configurations.
- With χ fixed by units, the encoder's maxima (Φ, ℓ_L, ℓ_R) equal `p439lib`'s exact values on 36 of 36 chirotopes (12 of the 69, 24 others at N = 8, 9).
- **Second encoding** (`xcheck442.py`): P438's `om438` truth-table GP clauses (one copy per lifting, tied on the ∞-sets), new selectors, sequential counter, no implied clauses, own formula for B; glucose4 with DRAT, drat-trim, minisat22 at N ≤ 11.

### 3.3 Results

| N | B, τ | first encoding (cadical153) | time | second encoding: glucose4 + drat-trim |
|---|---|---|---|---|
| 7 | 6, 10 | 4 of 4 UNSAT | 0.0 s | not run |
| 8 | 9, 14 | 5 of 5 UNSAT | 0.0 s | not run |
| 9 | 12, 18 | 6 of 6 UNSAT | 0.8 s | 6 of 6 UNSAT, s VERIFIED; minisat22 agrees |
| 10 | 16, 23 | 7 of 7 UNSAT | 4.0 s | 7 of 7, s VERIFIED; minisat22 agrees |
| 11 | 20, 28 | 8 of 8 UNSAT | 27 s | 8 of 8, s VERIFIED; minisat22 agrees |
| 12 | 25, 34 | 9 of 9 UNSAT | 99 s | 9 of 9, s VERIFIED |
| 13 | 30, 40 | 10 of 10 UNSAT | 739 s | QB: UNSAT (213 s), 2,573,858 proof lines, s VERIFIED. QL a = 13…19 (PH9): 7 of 7 UNSAT, s VERIFIED. QL a = 12: glucose4 finished and wrote its proof (792 MB; the script writes one only on UNSAT), drat-trim check stopped unfinished, so **not verified**. QL a = 11: not run |
| 14 | 36, 47 | QB UNSAT (371 s); QL not finished | | QB: UNSAT (917 s), 7,597,931 proof lines, **s VERIFIED** |
| 15 | 42, 54 | QB: **no verdict** (stopped by pid after about 45 CPU-min) | | not run |

- Times are on two shared cores with other jobs running.
- **Positive controls** (`dx=1`: B and τ lowered by one): SAT with a model that passes the direct GP check, exactly at the tight cases: N = 8: X = 9; and (9, 5). N = 9: X = 12; (12, 6), (11, 7), (10, 8). N = 10: X = 16; (16, 7). N = 11: X = 20; (20, 8), (19, 9), (18, 10), (17, 11). QB only at N = 12, 13, 14: SAT with X = 25, 30, 36 (21 s, 61 s, 197 s).
- At N = 9 the answer agrees with what was known: the 69 (LP value 11, ℓ_L = 8) are not violators (Φ = 9), and the true maximum with ℓ_L ≥ 8 is 10.
- CNF hashes (sha256, from `sha256sum`): `QB_N14_a0_dx0.cnf` f268ba4b…5615a7ec (36.3 MB; proof 825 MB, not archived), `QB_N13_a0_dx0.cnf` a7b89882…f8ff12c8, `QB_N12_a0_dx0.cnf` f8641f84…5c96af4f. `xcheck442.py` rebuilds each CNF deterministically.

### 3.4 What this gives, if it survives review
- **C_max at the lifting level for N ≤ 13**, hence for real paths. With T1, the induction base is N ≤ 13 instead of N ≤ 10.
- **Φ ≤ B(n) for N ≤ 14** at the lifting level, hence for real paths. The project's proved range is "R1\* at k ≤ 5 ((E_LP) at N ≤ 12)" (batch-22 register). N = 14, bound 36, is R1\* at k = 6, and N = 13, bound 30, is the even-n form. The 11-30 record named "the chirotope SAT at bound 36" as a decisive test that was never run; this is it. I have not checked the chain from R1\* at k = 6 to a statement about D(V); that is for the reviewer and Opus.
- It is not an LP-level statement: (E_LP) at N = 13, 14 is not shown (Φ_LP ≥ Φ_OM).

## 4. Profiles (PH3; `profile442.py`, `logs/profile_N*.log`)
g_N(x_L, x_R) = the largest Φ over all chirotopes with ℓ_L ≥ n − 2 + x_L and ℓ_R ≥ n − 2 + x_R (three liftings). Entries are B − g; "–" = no chirotope has such bands.

| N (B) | x_R ≤ 0, x_L = 0 | x_L = 1 | x_L = 2 | x_L = 3 | (1,1) | (2,0) | (2,1) | (3,0) |
|---|---|---|---|---|---|---|---|---|
| 8 (9) | 0 | 2 | – | – | – | – | – | – |
| 9 (12) | 0 | 1 | 2 (x_R = −1) | – | 3 | 3 | – | – |
| 10 (16) | 0 | 2 | 3 (x_R ≤ −1) | – | 3 | 4 | – | – |
| 11 (20) | 0 | 1 | 2 | 3 (x_R ≤ −1) | 2 | 2 | 4 | 4 |

- **Odd N:** B − g = x_L on the single heavy end: C_max is exactly sharp for every feasible x_L (1, 2 at N = 9; 1, 2, 3 at N = 11).
- **Even N:** B − g = x_L + 1 for x_L ≥ 1: C_max has one unit to spare (N = 8, 10).
- **Both ends heavy costs more** than max(x_L, x_R): (1,1) costs 3, 3, 2 at N = 9, 10, 11; (2,1) costs 4 at N = 11.
- Largest feasible x_L: 1, 2, 2, 3 at N = 8, 9, 10, 11.
- Every model's exact (U, Φ, ℓ_L, ℓ_R, c) and mask is in `out/profile_N*.jsonl` (PH4: the tight heavy-end chirotopes are there for the next round; they were not studied here).

## 5. T3
Not run as a search: §3 answers it exhaustively. **No lifting-level C_max violator exists at N = 11, 12, 13.** There was no hit to take to real heights. Whether the tight lifting-level examples of §4 are tight for real heights was not tested.

## 6. Stop rule and the S-rule
- C_max is **not refuted**; it is now checked for all chirotopes up to N = 13. It is **not proved** for all N: the step's core case stays open, and §2 says a local window lemma will not close it.
- My view on switching to the S-rule: **do not switch because of this round.** C_max is true at the lifting level wherever it can be checked, and that is exactly the level at which the new SAT tool gives proofs. The S-rule is false at the lifting level (257 hits in P441, all fake for real heights), so the same tool cannot certify it; it would need real-height reasoning from the start. If an all-N induction is the goal, neither has a closed step today.

## 7. Deviations and disclosures
1. **T2b was replaced** by PH3/PH5 (the same census, exact over all chirotopes). The cap-based N = 10 run was not needed.
2. **Ran before its label:** the `dx=1` positive-control option (added after the instant UNSATs at N = 7, 8) at N = 8–11; `cmaxsat` at N = 12 (only its QB line was seen before NOTE 1); `xcheck442` at N = 9, 10; `anat69.py` on the six N = 9 core-split models (never labelled; disclosed in NOTE 4); the QB positive controls at N = 12–14 (queued before NOTE 4).
3. **Bugs and reruns:** the first two launches of T1c/T1b died on an import path. T1c's third launch used `Joint` with k = 0, which then emitted no GP clauses; its brute-force line was invalid; fixed and rerun (the log was overwritten). No other result used k = 0 before the fix (T2a (a) ran after it).
4. **Stopped runs:** `cmaxsat` N = 14 was stopped by pid twice during its first QL query (no verdict) to free a core. The first `xcheck` N = 12 chain was stopped during a minisat22 run and relaunched with glucose4 only; its first QB process had already finished, so that record appears twice (both verified).
5. **DRAT proofs are not archived** (several GB). The CNFs are rebuilt by `xcheck442.py`; hashes of the three largest QB CNFs are in §3.3. The first-encoding (cadical153) runs have no proofs; for N = 13 QL and the profiles and core split there is only the first encoding.
6. **The core split and profiles** take "max Φ" by descending from the C_max bound, so they rest on §3 for everything above the first SAT value; each UNSAT step is in the logs.
7. **Scope:** uniform rank-3 chirotopes (vector configurations in general position), liftings = uniform rank-4 one-point liftings. "Holds for real paths" uses batch 23 §3 / batch 24 3e and is not re-derived here.
8. **Not checked by anyone:** everything. In particular `p442lib.Joint` is new; its checks are in §3.2.
9. PH9 ran easy-first (a = 13…19, then 12, 11) instead of 'a = 11 upward' as NOTE 5 says. `cmaxsat` N = 15 QB was stopped by pid without a verdict.
10. No pushes, no emails. Nothing was run on the PC or the Instabox.

## 8. Predictions

| prediction | outcome |
|---|---|
| T1b 0 failures (97 %) | MET |
| T1c UNSAT (99 %) | MET |
| T1 overall transfers (95 %) | MET |
| T2a all agree (93 %) | MET |
| T2b N = 8 / 9 / 10 complete (90 / 65 / 30 %); no violation (97 %) | replaced by PH3/PH5; complete at N = 8–11; no violation |
| T2c (CL) false at N = 9 (80 %) | MET |
| T2e N = 9 control within 10 min (70 %); N = 10 within 60 min (35 %); N = 11 decided (10 %) | MET; MET; **MET** (27 s; I was far too pessimistic) |
| T2 closes the core case for all N (3 %) | not closed |
| T3 a lifting-level violator at N = 11, 12 (10 %); a real one (3 %) | none exists (exhaustive) |
| PH1 N = 12 (75 %); N = 13 (45 %); N = 14 (20 %) all UNSAT within caps | MET; MET; N = 14 QB only, QL not finished |
| PH2 all verified (90 %) | MET (N = 11 and N = 12) |
| PH3 margin 0 at a heavy end for odd N ≤ 11 (85 %); a both-ends-heavy cell tight (40 %) | MET; did not happen (best −1) |
| PH5 ≤ 6 exact core triples at N = 9 (60 %); margin ≤ −1 except possibly κ = 3 (50 %) | MET (6 cells); MET (the one tight cell has κ = 3) |
| PH6 QB verified at N = 12, 13 (85 % if it finishes) | MET |
| PH9 every finished N = 13 QL query verified (92 %); a = 11 and a = 12 both finish (50 %) | MET for the 7 finished (a = 13…19); a = 12 and a = 11 did not finish (order was changed to easy-first, disclosed) |
| PH8 (a) N = 14 QB verified within 60 min (65 %); (b) N = 15 QB UNSAT if it finishes (90 %), finishes within 45 min (60 %); (c) N = 16 not reached (70 %) | (a) MET (28 min); (b) **not finished** (stopped after about 45 CPU-min, no verdict; my 60 % was wrong); (c) not reached |

## 9. Plain-language summary for Bear

- **What I was asked.** C_max is a candidate rule for an induction: "the total can never exceed the limit, and a heavy end costs the total as much as the end is overweight." Its induction step works except when both ends are heavy. I was to check the step in the stricter "lifting" model, try to close that last case, and otherwise hunt for a counterexample.
- **The step does carry over** to the lifting model, with nothing lost.
- **The last case did not close, and I can say why.** The missing unit comes from two different places in two different examples on 9 points. In one of them C_max holds with nothing to spare. So no single small "pattern rule" at one end can do the job, and the 8-point patterns from P438 stop helping from 11 points on, because the step has already counted them.
- **The good news is a new tool.** Instead of looking at shapes one at a time, I asked a SAT solver the whole question at once: "is there any arrangement of N points, and any way of lifting it, that breaks C_max?" It answers "no" in seconds to minutes:
  - C_max holds for every arrangement of up to **13 points** (up to 12 with machine-checked proof files).
  - The main limit itself (the total never exceeds B) holds for every arrangement of **14 points**, with a machine-checked proof. Until now it was proved up to 12 points; 14 points is the case "k = 6" that the project had on hold as too expensive. The 15-point run did not finish in this session (stopped after 45 minutes, no answer either way).
- **No counterexample exists** at 11, 12 or 13 points, real or fake. Nothing had to be checked with real heights.
- **C_max is exactly sharp:** at 11 points there are arrangements that meet it with equality for ends that are 1, 2 and 3 over.
- **Caution.** The solver set-up is new code from this session. I tested it against brute force and against the reviewed code, and rebuilt the key answers with a second set-up plus proof files, but nobody has reviewed it. The "14 points" claim should not be repeated anywhere until a cold review has redone it.

## 10. Suggested next path

1. **Cold review of this record first**, before anything is built on it. Load-bearing, in order: §3.1–3.3 (the encoder, the N = 13, 14 QB proofs: rebuild the CNF with own code, rerun, check with drat-trim), §3.4 (does QB at N = 14 give R1\* at k = 6 as I read it), §1 (T1), §2.2 (the tight core-case chirotope).
2. **Finish the cheap exhaustive runs on the PC** (bundle `math-lab/p442/`, `README-PC-bundle.md`; 4 cores): the heavy-end half of C_max(14), then QB at N = 15 and N = 16. Each query is one process and one line of output.
3. **Use the tool on the main statement directly.** If the review confirms it, Φ ≤ B(n) at larger N is now a matter of solver time, not of an induction. Estimate from the growth so far (×3–4 per point for QB): N = 16 in hours on one core. This is the fastest way to extend the proved range.
4. **For an all-N proof, change what the induction carries.** §2 and §4 say the right object is not "one end's weight" but the extremal structure: the table in §4 is the start of an exact two-ended law, and the tool can now list **every** chirotope with Φ = B(n) or B(n) − 1 and given end weights at N ≤ 12 in minutes. A stability statement ("Φ ≥ B − 1 forces the family or a short list of neighbours") is checkable size by size and is the kind of statement an induction can carry. I would aim Fable at that, after the review.
5. **Do not switch to the S-rule** on the strength of this round (§6).
