# Batch 25 cold review: referee report (P442 Fable, P441 Opus, P440 Opus), 2026-12-14

Referee: Claude (Opus 5.5), fresh window. I did not see how the records were made. Everything ran in my cloud container (2 cores, 7 GB). I did not use Bear's PC or the Instabox, because P443 is running on them. I wrote my own code and logs (`referee-batch25-2026-12-14.zip`). Every number below comes from something I ran or read, and each one says which.

## 0. Headline

1. **P442's main result stands, reproduced with my own encoder.** C_max holds at the lifting level for every chirotope at N ≤ 13 (all queries UNSAT, my CNF, cadical153). Φ_OM ≤ B(n) holds at N = 14 (B = 36): my own CNF is UNSAT with two solvers (cadical153 1,697 s, kissat404 991 s). I also regenerated P442's glucose4 proof on xcheck's CNF and checked it with drat-trim myself: 7,597,931 lines, s VERIFIED. My own N = 14 proof run died of memory (§2.3). xcheck442's CNF rebuilds byte for byte: sha256 matches the record at N = 12, 13 and 14. Its meaning matches exact maxima on 120 fixed-χ queries.
2. **The chain to R1\* at k = 6 is right** (§3): QB(14) UNSAT ⇒ Φ_OM ≤ 36 ⇒ Φ_true ≤ 36 for every generic planar path with 14 points. It is LP-free. It relies only on the reviewed open-path/Gale reduction, plus two facts I re-derived here: the term identity X(S) = ι·η and the inclusion of height patterns in liftings.
3. **NEW, serious: the S-rule is FALSE for real heights.** P440/P441's "all 257 (+24) S-rule hits are fake" is wrong, because of a bug in the stage-R code (`p439real.real_check`, E1). That code discards the exact test's "yes" whenever its float LP rounding fails, and at stage R's coordinate scale it always fails. I ran P441's own `stage_R`, unchanged, on its own realisations. Its exact test returned "yes" on 3 of 3 and 10 of 10 realisations, yet the verdict printed was "lifting-level only". Three exact counterexamples are below, each with integer vectors and integer heights, checked by a 60-line script that uses nothing but exact determinants:
   - N = 10, `0x5695aa9735a154ac595a9d4aca66ca` (P440's first hit and P441's control K2): A + Z = 8 + 7 = 15 > 14;
   - N = 10, `0x56a5aab535a554ac594a9d5acaaec7` (P441 excess 2): A + Z = 8 + 8 = 16 > 14;
   - N = 11, `0x9292ad68b536d52974aca56a552a7a560b5394ad5`: A + Z = 9 + 8 = 17 > 16.

   Of the 281 distinct S-rule hit chirotopes, **242 have an exact real counterexample**, including all 24 of P440's and all 92 at N = 11. The other 39 are refuted (exact Gordan) on each of the 10 realisations I tried, which is not a decision for the chirotope. **Bear's second candidate, the S-rule, is dead for real paths.**
4. C_max is not touched by E1. P441 found no lifting-level C_max hit, so stage R never ran on C_max, and P442 is exhaustive at the lifting level. R-end and (V2) had no lifting-level hits, so they are untouched too.

## 1. Verdict table

| claim | verdict | evidence (mine unless said) |
|---|---|---|
| **A1** joint encoder, validation | **CONFIRMED (OWN)** | Own encoder `refenc.py` (∞-sets as shared χ variables, truth-table GP clauses, own crossing selector, own half-totalizers with a P/M link; no p442lib/om438/own_om code). Checks (`logs/validate.log`): chirotopes with χ(012)=+: 192 / 11,904 at N = 5 / 6, equal to a numpy brute force over all 2^10 / 2^20 sign maps. Lifting counts m = 5: 10 (×4), m = 6: 148, 148, 144, 144, equal to brute force over 2^15 sign vectors and to own_om. Crossing selectors equal own_om.crossing_sets on 200 random chirotopes. Exact maxima equal p439lib RC2 on 96 of 96 (N = 7, 8, 9; X, L, R) and brute force over all liftings on 15 of 15 (N = 6). Reading p442lib.Joint: GP relations, selectors (P = cross ∧ +, Q = ¬cross ∨ +, term = P + Q − 1) and "k + m of 2m" are right. χ(012) = + is a valid normalisation: reorienting ∞ maps every lifting of χ to one of −χ with the same terms. Note: the 3-term GP relations characterise uniform chirotopes, so the CNF is exact, not just a superset. |
| **A2** C_max(N) lifting level, N ≤ 13 | **CONFIRMED (OWN)** | My encoder, cadical153: every query UNSAT at N = 7–13 (QB and QL a = n−1 … 2n−5). N = 11: 8/8 (max 10.5 s); N = 12: 9/9 (QB 19.9 s, a = 10 100.2 s, a = 11 28.3 s); **N = 13: 10/10 (QB 206.7 s, a = 11 1,547.8 s, a = 12 380.3 s, a = 13 46.1 s, rest < 3 s)**. So the two N = 13 queries without a DRAT proof in P442 (a = 11, 12) are now UNSAT in a second, independent encoding, **each with a drat-trim-verified glucose4 proof of my CNF** (§2.3). Every query of C_max(13) now has a checked proof. |
| **A3** Φ_OM ≤ B(n) at N = 13, 14 | **CONFIRMED (OWN)** | My CNF: N = 13 QB UNSAT 206.7 s; **N = 14 QB UNSAT 1,696.8 s** (2,363 vars, 1,207,678 clauses, sha256 e51e342a…58326). xcheck442 CNF rebuilt with its own `build()`: N = 12 f8641f84…5c96af4f, N = 13 a7b89882…f8ff12c8, **N = 14 f268ba4b161d3cbdd1e63bba076e83d2fcfdd078a58ed4605f3ade1b5615a7ec (36,306,237 bytes)**, all equal to §3.3. Meaning: xcheck's QB/QL CNFs with χ fixed by units are SAT exactly when the exact maxima (p439lib RC2) reach the threshold, 120/120 queries at N = 8, 9 (`logs/xc_rebuild_1.log`). **I regenerated the N = 14 proof myself** on the rebuilt CNF: glucose4 UNSAT 1,050.5 s, 7,597,931 lines (the record's count), 824,993,820 bytes; **drat-trim s VERIFIED** (857.7 s). My own CNF is also UNSAT with kissat404 (991.2 s). |
| **A4** positive controls | **CONFIRMED (OWN)** N ≤ 12 | dx = 1 with my encoder: SAT exactly at the tight cases, every model passes my direct GP and value checks. N = 7: X 6; (5,5). N = 8: X 9. N = 9: X 12; (11,7), (10,8). N = 10: X 16; QL a ≥ 8 UNSAT. N = 11: X 20; (19,9), (18,10), (17,11); a ≥ 12 UNSAT. These are the same tight cases as P442. N = 12 QB dx = 1: SAT, X = 25 (8.8 s; GP-checked). N = 13, 14 not rerun (N = 14 is the conic/Theorem C family, X = 36, as P441's K3 shows). |
| **A5** chain to R1\* at k = 6 | **CONFIRMED (by reading + own derivation)**, with a scope note | §3. Φ_OM ≤ 36 at N = 14 ⇒ Φ_true ≤ 36 for every generic planar path with 14 points ⇒ R1\* at k = 6 by the reviewed reduction ("R1\* at k needs only N = 2k + 2"). It is LP-free. "Holds for real paths" follows as stated, for C_max too, because the real Φ, ℓ_L, ℓ_R are maxima over a subset of the liftings. The degree consequence (deg ≤ D(15) = 21) uses the reviewed L1/L2 identities, which I did not re-check. |
| **A6** T1 (restriction, Lemma E, step 1, corner block, parity) | **CONFIRMED (OWN + by reading)** | I re-did the algebra of §1 (iv) and the parity remark by hand. They are right: U(γ) = U(γ_R) + a_R, and a_L(γ) = a_L(γ_R) + c. Corner block, own code: χ free on 6 labels with the four dominoes crossing and all + is UNSAT; dropping any one + gives SAT with a GP-checked model. Brute force over all 11,904 chirotopes: 60 have the four crossing, and **all 60** (P442 did 40) have max corner sum 2 over all 2^15 liftings. T1b: 40 of the 312, recomputed with own maxima: step 1, Lemma E and both mirrors hold, 0 failures. |
| **A7** core case: (CL) false on the 69; tight chirotope; §2.3 | **CONFIRMED (OWN)** for the numbers; §2.3 **CONFIRMED (by reading)** | `0xd4b6973a4b4669b3a30ca`: U 11, Φ 11, ℓ_L 7, ℓ_R 6, crossing corners (1,7), (1,8), (2,8), κ 3, x = (1,0), core case, C_max margin 0. Minor γ_R: (U, Φ, ℓ_L, ℓ_R) = (5, 5, 4, 3), and Lemma E is tight (5 + 6 = 11). Five of the 69: Φ 9, ℓ_L 8, ℓ_R 6, γ_R (5, 5, 5, 3), Lemma E loss 2, (CL) = 19 > 18. §2.3: an 8-label consecutive window at the left end lies inside labels 0 … n−2 once n − 2 ≥ 7, i.e. N ≥ 10. The record's "N ≥ 11" is safe. |
| **A8** core census and profiles | **CONFIRMED in part (OWN)** | The single-heavy-end profile is reproduced by my positive controls. Odd N: B − g = x_L (N = 9: 1, 2; N = 11: 1, 2, 3). N = 10, x_L = 1: one unit to spare (QL a = 8, dx = 1 UNSAT). Core-cell counts (6/17/31) and the two-ends-heavy entries: NOT CHECKED. |
| **A9** process | **CONFIRMED WITH FIXES** | jobs442.cmd and log mtimes agree with NOTES 1–6 (e.g. NOTE 3 06:47 after xc_N11 at 06:46:16 and cmaxsat_N13 at 06:46:51; NOTE 4 07:16 after xc_N14_QB at 07:15:30). PH1 (N = 13, 14 launch 14:34:31Z) and PH9 (15:23:42Z) were launched in the same clock minute as their labels, so the order cannot be resolved from the files. Fixes: E6 (T2e ran in the plain form, not the preregistered necessary-violator form), E7. Prediction outcomes match the logs. |
| **B1** C_max lifting score, controls K1–K3 | **CONFIRMED (by reading + logs)** | `p441walk.score('C')`: separate RC2 maxima of X, of the sets with S[0] ≤ 1, and of those with S[3] ≥ n−1; margin = max(Φ − B, Φ + max(ℓ_L, ℓ_R) − τ). This is P436/P442's definition. controls441.log: K1 Φ 9, ℓ_L 8, ℓ_R 6, margin −1 (two of the 69); K3 tight starts at margin 0 (N = 12, 13, 14). **K2's stage-R line is wrong** (E1). |
| **B2** stage R (patterns above budget, height LP, exact Gordan) | **REFUTED** | E1. In `p439real.real_check`, a pattern counts as "real" only if `heights_lp` returns a rounded point. Otherwise the exact `realise17.realisable` is called and a "yes" is ignored. `heights_lp` rounds h with limit_denominator(10^8), but at |G| ≈ 10^4 the LP vertex has |h| ≈ 10^−12. It returned None on **60 of 60** genuine height patterns, and the exact test said "yes" on all 60 (`logs/`, `test_heights_lp.py`). Replays of P441's **unchanged** `stage_R` (`replay_stageR.py`): K2 hit, exact test "yes" on 3/3, verdict "lifting-level only"; excess-2 hit `0x56a5aab5…aaec7`, exact test "yes" on 10/10, verdict "lifting-level only (10 realisations, 0 undecided)". Own stage R (`refstageR.py`: own lifting enumeration, own det4 forms, exact verification of every "yes" and every Gordan certificate in Fractions): **242 of the 281 distinct hit chirotopes are real counterexamples**: all 92 at N = 11, 77 of 106 N = 10 excess-2, 49 of 59 N = 10 excess-1, and all 24 of P440's. The other 39 are refuted on each of 10 realisations, so they are undecided for the chirotope. |
| **B3** reported numbers | **CONFIRMED WITH FIXES** | Evaluations from the logs, first launch + relaunch: W1 2,591 + 10,969 = 13,560; W2 730 + 3,861 = 4,591; W3 3,716 + 58,168 = 61,884; W4 5,239 + 15,465 = 20,704. All equal to the record. Best margins as recorded, and S hits 282 (257 distinct). Instabox: 34 cubes complete with 0 violations, but E4 on the model count. NOTE 2 patch and relaunch: consistent with jobs441.cmd and the log headers. |
| **C1** P440 S-rule hits: realisable, "no height pattern" on 270 realisations | realisable: **CONFIRMED (OWN)**; "no height pattern": **REFUTED** | Own stage R: **all 24** P440 chirotopes have an exact real counterexample (A + Z = 15 > 14; 22 on the first 2 realisations, the other 2 within 8 more). The first hit is real on 3 of my realisations, and P441's own replay gets "yes" on its 3. P440 used the same `real_check` (`S_hits_real.json` stores no certificates). |
| **C2** R-end, (V2): 0 hits | **CONFIRMED (by reading logs)** | Evidence only; E1 does not touch it (no stage R was needed). |
| **D1** "C_max lifting level N ≤ 13, Φ_OM ≤ B(n) N ≤ 14" established (computer-assisted) | **YES** | Two independent encodings agree on every query. Every query has a drat-trim-checked proof. P442's second encoding covers N ≤ 12, N = 13 QB and QL a = 13–19, and N = 14 QB (I re-verified N = 14). Mine covers N = 13 QL a = 11 and a = 12. |
| **D2** what must not be built on | see §5 | |

## 2. What I ran

### 2.1 Own encoder and validation
`code/refenc.py`, `code/validate.py` → `logs/validate.log`. Numbers as in A1.

### 2.2 The exhaustive queries
`code/refquery.py`, `code/runsize.sh`. Logs: `logs/run_N7_11.log`, `run_N12.log`, `run_N13_QB.log`, `run_N13_QL.log`, `run_N14_QB.log`. Every SAT model (dx = 1) is checked directly from the definitions: the χ GP relations, the lifting's GP relations, and the sums recomputed from the crossing pairs.

| N | B, τ | my encoder (cadical153) | queries | times |
|---|---|---|---|---|
| 7–10 | | all UNSAT | 4, 5, 6, 7 | ≤ 0.9 s |
| 11 | 20, 28 | all UNSAT | 8 | QB 2.9 s, a = 9 10.5 s, a = 10 4.3 s |
| 12 | 25, 34 | all UNSAT | 9 | QB 19.9, a = 10 100.2, a = 11 28.3 s |
| 13 | 30, 40 | **all UNSAT** | 10 | QB 206.7, a = 11 1,547.8, a = 12 380.3, a = 13 46.1 s |
| 14 | 36, 47 | **QB UNSAT** | 1 | 1,696.8 s |

N = 14 QL (heavy-end half of C_max(14)) and N = 15: not run. They are in P443 and would take hours on 2 cores.

### 2.3 DRAT
`out_proof/`, `logs/run_chain2.log`, `logs/run_N14_QB_kissat.log`, `logs/xc_drat_N14.log` (the OOM-killed run left `logs/run_N14_QB_drat.log` empty; the kill is noted in `logs/jobs.cmd`).

| run | CNF (sha256) | result |
|---|---|---|
| own, N = 13 QL a = 12 | 573246d2…bcf272 | glucose4 UNSAT 448.4 s; 3,025,433 proof lines; **drat-trim s VERIFIED** (389.0 s) |
| own, N = 13 QL a = 11 | 193f7033…e13405 | glucose4 UNSAT 967.2 s; 6,570,144 proof lines; **drat-trim s VERIFIED** (1,128.6 s) |
| own, N = 14 QB | e51e342a…58326 | cadical153 UNSAT 1,696.8 s; kissat404 UNSAT 991.2 s. glucose4 with proof: **killed by the container's memory limit** (pysat keeps the proof in RAM; 5.2 GB at the kill, ~45 min), no verdict, no own N = 14 proof |
| P442's xcheck, N = 14 QB (rebuilt, sha f268ba4b…5615a7ec checked first) | | glucose4 UNSAT 1,050.5 s; **7,597,931 lines** (same as the record); 824,993,820 bytes; **drat-trim s VERIFIED** (857.7 s) |

So every query of C_max(13) and QB(14) has a checked proof. A proof of QB(14) in my own encoding would need a solver that writes its proof to disk (a CaDiCaL or Kissat binary), or a machine with more RAM. My attempt to build those binaries was blocked in this session.

### 2.4 Stage R rerun (own) and the replays
`code/refstageR.py` (sweep over all 281 distinct hit chirotopes: P441's 257 and P440's 24; `out/stageR_own.jsonl`, `logs/stageR_sweep.log`), `code/verify_witness.py` (`logs/verify_witnesses.log`), `code/replay_stageR.py` (`logs/replay_K2.log`, `logs/replay_m2.log`), `code/test_heights_lp.py`. The three witnesses (integer G, integer h, pattern) are in `out/S_rule_real_counterexamples.json`.

| set | chirotopes | real counterexample found (own, exact) | refuted on every realisation tried (10 each) |
|---|---|---|---|
| P440 N = 10, excess 1 | 24 | 24 | 0 |
| P441 N = 10, excess 1 | 59 | 49 | 10 |
| P441 N = 10, excess 2 | 106 | 77 | 29 |
| P441 N = 11, excess 1 | 92 | 92 | 0 |
| **all** | **281** | **242** | **39** |

First pass: 2 realisations each (3 for P440's first hit). Second pass, for the 55 still open: 8 more realisations each (`logs/stageR_more.log`), which found 16 more. Every chirotope has exactly one lifting pattern above the budget on the A/Z sets (complete enumeration), as P440 said. The error is only in deciding it.

Disclosure: my first sweep had its own bug: integer division in my Gordan solve gave floats, and 10 cases came out "unknown". I killed it, fixed it (Fractions throughout, plus an assertion), and reran everything. The table is from the rerun. The "yes" verdicts never depended on that code path: each one is a rounded point checked exactly, and three were rechecked from scratch.

## 3. A5: from QB(14) to R1\* at k = 6

1. QB(14) UNSAT says: no uniform rank-3 chirotope χ on 14 labels has a uniform rank-4 lifting X with Σ_{crossing (i,j)} X(i−1, i, j−1, j) ≥ 37. So Φ_OM(χ) ≤ 36 = B(13) = k² with k = 6.
2. Real heights give liftings. Take the points (g_x, h_x) with ∞ = (0,0,0,1) last. Then det4(a,b,c,∞) = det3(g_a, g_b, g_c), so the contraction is χ. det4 is a real determinant, so the GP relations hold, and generic h gives a uniform lifting. I checked numerically that this convention gives a GP-valid lifting of χ on every realisation in my stage R. Non-generic h cannot do better: perturbing along ±d, one of the two signs does not lower the sum.
3. Terms. Expanding along the height column gives det4 = −Σ_x λ_x h_x with λ = (det bcd, −det acd, det abd, −det abc). For a crossing pair, λ is one-signed with sign σ = sign det(g_i, g_{j−1}, g_j). The open-path form has ι = −σ and η = sign of Σ α h with α = σλ > 0, so η = −σ·X(S) and **ι·η = X(S)**. This is exact and holds pair by pair, so Σ ι η = the lifting sum. A global flip of either convention changes nothing, since h ↦ −h and (X ↦ −X on the non-∞ sets, with ∞ reoriented) are symmetries.
4. Hence Φ_true(γ) ≤ Φ_OM(χ) ≤ 36 for every generic planar path of 14 vectors. By the reviewed reduction (Gale dictionary / open-path form, batches 4–5; "R1\* at k needs only N = 2k+2", batches 19–20), this is **R1\* at k = 6, i.e. V = 15**. It is new: the proved range was k ≤ 5.
5. It is LP-free. It does not use Q or (E_LP). What it uses: the 3-term GP relations are necessary for real liftings (classical), and the reduction above. The degree reading (with 2·deg = x_v + w_v and |w_v| ≤ k: deg ≤ (36 + 6)/2 = 21 = D(15)) uses P346 L1/L2 as quoted in the project. I did not re-check them.
6. N = 13, bound 30 = k² − k, is the even form of (Q) per the project docs. Its consequence is NOT CHECKED.
7. "Holds for real paths" for C_max: real Φ, ℓ_L, ℓ_R are maxima over height liftings ⊂ all liftings, each taken separately. So C_max at the lifting level implies it for real heights. Right as stated.

## 4. Errors

- **E1 (critical; P441 B2, K2; P440 C1; code `p439real.real_check`, also in P439's archive).** `real_check` decides "real" only by `heights_lp`'s rounded point. When that fails it calls the exact `realisable`, appends the result to `certs`, blocks the pattern and moves on, so a "yes" is lost. `real_ge` then drops `certs`. At stage R's scale (integer G up to 10^4), `heights_lp` fails on every genuine pattern (60/60), so stage R cannot report a real counterexample. All "lifting-level only" verdicts of P440/P441 are void, and the S-rule is false for real heights (§0, §2.4). Fix: treat `realisable(...) == 'yes'` as found, and scale the LP (normalise rows, as `realisable` does) or round with a scale-aware denominator. Then rerun stage R on every stored hit. P439's (V1) N = 10 rescue logged an 8-weight certificate, so that "no" came from the exact test and is not affected. Any other `real_check` "no" without a logged certificate should be rechecked.
- **E2 (P440 record "What this shows" 2–3, plain summary).** "First explicit fake patterns at the lifting level" and "max over real heights of A + Z ≤ 14 on each of these 270 real paths" are false. All 24 chirotopes have real counterexamples.
- **E3 (P442 §6, P441 summary, brief §2).** "257 S-rule hits, all fake for real heights" is false (E1). P442's advice not to switch to the S-rule still stands, now for the stronger reason that the S-rule is refuted.
- **E4 (P441 Instabox).** "34 of 1,024 cubes complete, 3,004,150 models": the 34 complete cubes hold **1,440,053** models. The other 1,564,097 are in the 4 cap-stopped cubes (c5, c15, c30, c76). 0 violations either way.
- **E5 (P442 NOTE 3).** "N = 14 QL was restarted at 14:46Z": jobs442.cmd says 14:47:18Z. Cosmetic.
- **E6 (P442 T2e, process).** The preregistered T2e was the necessary-violator form (x_L ≥ 1, ℓ_R ≥ n+1−κ, …). cmaxsat ran with nec = 0, the plain form (log headers "nec 0"). That form is stronger, since its UNSAT implies the registered one. But the change is not listed in §7.
- **E7 (P442 §3.1 wording).** "3-term GP only: a superset" should read "exactly the uniform chirotopes (3-term GP characterises them)". Harmless.
- **E8 (prediction outcomes that follow from E1).** P441: "a real S-rule counterexample (10 %)" was MET, not "not found", and "all four survive at the real level by morning (80 %)" FAILED, not MET. P440: "attained by real heights on some realisation (35 %)" was MET, not "not on any of the 270 tested".

## 5. What this changes

- **Proved, computer-assisted, two independent encodings, every query DRAT-checked:** C_max at the lifting level (hence for real paths) for **N ≤ 13**, and Φ_OM ≤ B(n) for **N ≤ 14**, hence **R1\* at k = 6**.
- **The S-rule is refuted for real paths** at N = 10 and 11, with exact integer witnesses. It is out as an inductive hypothesis. P440's "the lifting model leaks at N = 10" is not shown either: its examples are real.
- **Do not build on:** any P440/P441 "no real heights" verdict; P441's K2 control; and the P442 §6 sentence on the S-rule. Re-derive any earlier stage-R-type "fake" verdict made with `p439real.real_check` before using it.
- C_max, R-end and (V2) status is unchanged by E1.

## 6. Suggested next step

1. **Fix `real_check` (E1)**, add correction headers to P440 and P441 (E2, E3, E8), and sweep the archive for other "fake" verdicts that came from `real_check`. The S-rule needs no more work: 242 exact counterexamples settle it.
2. **Bank R1\* at k = 6** as an addendum after a short write-up review: QB(14) in two encodings, DRAT, and the chain of §3. Keep the S-rule refutation in the same addendum as a negative result with its witnesses.
3. **Extend by computation, as P442 §10.3 says.** QB at N = 15, 16 (k = 7 at N = 16) is now the fastest way to push the proved range. P443 is already running it. A size counts only when every query is UNSAT and, ideally, DRAT-checked.
4. For an all-N proof, C_max stays the candidate, and the S-rule should be dropped. Fable's §10.4 suggestion (a stability statement near Φ = B) is checkable size by size with the new tool.
