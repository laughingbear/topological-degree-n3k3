> **CORRECTION (batch 25 cold review, 2026-12-14; outcome logged in g1arch/prereg11.txt 10:26 PT).** Every "lifting-level only" / "fake" / "no height pattern" verdict in this record is VOID: stage R used `p439real.real_check`, which discards an exact `realisable` 'yes' when the float LP rounding fails (error E1). The S-rule is FALSE for real paths: 242 of the 281 hit chirotopes (P440's 24 + P441's 257) have exact real counterexamples (e.g. N = 10 `0x5695aa97…`: A + Z = 15 > 14). The prediction outcomes that depend on stage R are reversed (E8). C_max, R-end and (V2) results are not affected. See REPORT-batch25-referee-2026-12-14.md.

# P441 — overnight kill test of C_max, R-end, the S-rule and (V2), decided at the real-height level (Opus 5.5, 2026-12-13 19:14 – 2026-12-14 06:33 PT) — UNREVIEWED

- Prereg `math-lab/g1arch/prereg11.txt`: P441 PREREG (19:14), NOTE 1 (19:25), CHECK-IN 1 + NOTE 2 (21:31), CHECK-IN 2 (23:31), NOTE 3 (23:52),
  CHECK-IN 3 (01:31), NOTE 4 (~01:35), CHECK-IN 4 (03:37), CHECK-IN 5 (05:16), NOTE 5 (~05:41), RESULT (06:33).
- Handoff: `math-lab/HANDOFF-overnight-2026-12-13.md`. Bear's go 19:11 PT ("any and all tests ... on queue overnight; C_max priority").
- Archives: `p441_pc.tar.gz` (sha 87c93812e840ea7c610e526da9a5997c180dc8fa788dd3c6aa56e5b6d13d528b: `p441walk.py`, `p439lib.py`, `p439real.py`,
  `starts441.json`, `jobs441.cmd`, `controls441.log`, every walk log, `*_hits.jsonl`, `*_real.jsonl`, `S10_margin2_stageR.jsonl`,
  `S_unchecked_stageR.jsonl`); `p441_instabox.tgz` (sha 4db5d777c16d5e905809671ac1ad59e7b89c60288b37d0958639d93b8c3119d4: N = 11 cube JSONs,
  probe, logs, `run11.sh`).
- Machines: Bear's PC (Claude Science kernel VM, 4 cores) for the walks and all stage-R checks; the Instabox (4 cores) for the N = 11
  exhaustive LP-level count (paused at its 480-min cap 03:13, resumed 03:36, workers preserved).

## Method
- **Stage L:** lifting-level score with P439's `p439lib` (batch-23 referee's `own_om` lifting CNF, RC2 maxima, SAT bisection for min forms).
  C_max margin = max(Φ_OM − B(n), Φ_OM + max(ℓ_L,OM, ℓ_R,OM) − τ), τ = B(n) + n − 2 (separate maxima, as in P433/P436). R-end, S-rule, (V2)
  as in P439/P440 (A = D2_0, Z = D2_{n−1}).
- **Search:** P440's chirotope walk (flip one triple, keep only if every 3-term rank-3 GP relation through it holds; accept non-decreasing
  score; restart after 300 stale steps). Starts: P440's 33 + the signed conic family C_t (N = 10, 12, 14), Theorem C prefixes N = 13, 14,
  random integer configurations N = 13, 14 (`starts441.json`, 62 starts).
- **Stage R** (inline, and by hand for capped hits): up to 10 realisations per chirotope (vectorised hinge realiser, exact integer recheck of
  every triple); on each, complete enumeration of the lifting patterns above the budget on the sets that enter the statement, each decided
  by height LP with exact recheck, infeasible ones by exact Gordan (`p439real.real_check`). C_max: real ℓ_e first, then Φ.

## Controls (`controls441.log`): PASS
- K1: two of the 69 (N = 9): Φ_OM = 9, ℓ_L = 8, ℓ_R = 6, margin −1 (batch 23).
- K2: P440's first S-rule hit `0x5695aa97…`: margin +1 (U = 17); stage R: no real heights on 3 realisations (P440).
- K3: one C_max evaluation 1.7–5.6 s at N = 11–13, 9.4 s at N = 14; C_t and Theorem C prefixes sit at margin 0 (tight).

## Results
| statement | N | evaluations | lifting-level hits | best lifting margin | real counterexamples |
|---|---|---|---|---|---|
| **C_max** | 11, 12 | 13,560 | **0** | 0 (only on tight starts) | none |
| **C_max** | 13, 14 | 4,591 | **0** | −18 at N = 13; 0 at N = 14 (only on C_t) | none |
| R-end | 9–12 | 61,884 (shared with S) | 0 | 0 | none |
| S-rule | 9–12 | (shared) | **257 distinct** | **+2** (N = 10, A + Z = 16 > 14) | **none: all 257 lifting-level only** |
| (V2) | 9–12 | 20,704 | 0 | 0 | none |

- S-rule hits: N = 10, U = 17: 106 with excess 2, 59 with excess 1; N = 11, U = 18: 92 with excess 1. Every one decided: 10 realisations
  each, 0 undecided, no height pattern above the budget. (P440 had found excess 1 at N = 10; excess 2 is new, and also fake.)
- C_max: random starts climb but stay well below the bound (best −6 at N = 11 and −9 at N = 12 from random starts); margin 0 is reached
  only on the known tight families, and the walk never passed it.
- **Instabox, exhaustive LP-level C_max at N = 11** (cmax436, K = 10): 34 of 1,024 cubes complete, 4 stopped by the cap, 3,004,150 models,
  **0 violations**. Not complete (cubes take 30 s to ~95 min; ~4 cubes/h on 4 workers). Resumable (`/data/p441/run11.sh`).

## Predictions
| prediction | outcome |
|---|---|
| controls pass (85 %) | MET |
| lifting-level C_max hit at N = 11–14 (25 %) | not found |
| real C_max counterexample (5 %) | not found |
| N = 11 exhaustive count completes (15 %) | FAILED (34 of 1,024) |
| LP-level C_max violator at N = 11 among completed cubes (30 %) | not found |
| new lifting-level S-rule hit (60 %) / real (10 %) | MET (257) / not found |
| R-end lifting hit (20 %) / real (5 %) | not found / not found |
| (V2) lifting hit (10 %) / real (3 %) | not found / not found |
| all four survive at the real level by morning (80 %) | MET |

## Deviations and limits
- NOTE 2 (21:31): the S-rule's fake hits cost ~70 s of stage R each and starved the R-end half of W3; the walker was patched (stage R
  capped at 15 hits per statement and N; later hits recorded) and all four walks relaunched with new seeds. The capped hits (151) were then
  checked by hand (NOTES 3–5); every hit got stage R.
- Walk search only: "no hit" is evidence, not a proof. Coverage at N = 13, 14 is thin (one evaluation ~5–10 s). Real-height verdicts are
  per realisation (10 per chirotope); other realisations were not excluded in general.
- The N = 11 exhaustive count is a ~3 % sample of the cubes, not a result about N = 11.

## Plain-language summary for Bear
Overnight, the computer hunted for counterexamples to all four rules, first in the looser lifting model and then, for anything it found,
with real heights on real drawings. C_max held everywhere: no break even in the looser model, at 11 to 14 points; it only ever touches its
limit on the special shapes that are known to sit exactly on it. R-end and (V2) also never broke. The S-rule broke 257 times in the looser
model (now by up to 2), but every one of those is fake: no real choice of heights breaks it. So all four rules survive at the level that
matters. The full check of every 11-point shape for C_max got about 3 % of the way and found nothing.

## Suggested next path
1. The Fable hand step on C_max's core case (brief P442, written 2026-12-14 06:17 PT, package `math-lab/p442-package-2026-12-14.zip`).
2. P440 + P441 in the next batched cold review, together with P442's outcome.
3. If C_max does not close: the S-rule as the second candidate (Bear, 06:14 PT).
