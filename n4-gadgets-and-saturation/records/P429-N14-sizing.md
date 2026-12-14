# P429 — sizing (E_LP) at N = 14 (k = 6) with Lemma E as a filter (Opus 5.5, 2026-12-13, 09:01–10:05 PT) — UNREVIEWED, evidence/planning only

- Prereg `math-lab/g1arch/prereg11.txt`: P429 (09:01), NOTE 1 (09:02), NOTE 2 (09:32), RESULT (10:04) and a correction line.
- Archive `math-lab/p429/p429_code_logs.tar.xz` (b16c0dab…493f), extracted in `math-lab/p429/p429/`: `size429.py`, `stop14.log`, `levels14.jsonl`, `run14.log`, `sum429.txt`, `jobs429.cmd`, the control logs `ctl_*`, the discarded first run `void_*`.
- Where: the cloud container (2 cores). The PC was left to P425 and Fable.
- Code: a wrapper around the **batch-20 referee's code, imported unchanged** (`enc20`, `om20`, `levels20.max_packing`, `dend20.band_blocks`; zip 1ad73e91…705c). CaDiCaL 1.9.5. Every model's crossing set is recomputed and asserted.
- **Nothing about (E_LP) at N = 14 is claimed.**

## Control
At N = 12 the wrapper reproduces the referee's table exactly:
- max U = 41 (Σy ≥ 42 UNSAT);
- levels u = 41…37: hard tables 1, 4, 20, 77, 69 and block clauses 0, 1, 1, 7, 31.

## Results at N = 14 (n = 13, B(13) = 36; 66 crossing pairs)
- **Max U = 61:** Σy ≥ 61 is SAT, and Σy ≥ 62 was solved UNSAT.
- **Levels** (from `sum429.txt`; "models" = tables met by the level enumeration, i.e. block clauses + hard tables):

| u | finished | seconds | models | block clauses | hard | hard passing Lemma E |
|---|---|---|---|---|---|---|
| 61–56 | yes | ≤ 10 each | 937 in all | 101 | 836 | 680 |
| 55 | yes | 37 | 1,840 | 188 | 1,652 | 1,383 |
| 54 | yes | 42 | 1,488 | 396 | 1,092 | 878 |
| 53 | yes | 137 | 6,172 | 884 | 5,288 | 4,460 |
| 52 | yes | 132 | 3,730 | 1,282 | 2,448 | 1,810 |
| 51 | yes | 477 | 16,557 | 2,689 | 13,868 | 11,560 |
| 50 | yes | 529 | 10,082 | 3,178 | 6,904 | 5,213 |
| 49 | no (900 s cap) | 900 | 21,223 | 4,805 | 16,418 | 13,198 |
| 48 | no | 901 | 9,615 | 4,178 | 5,437 | 3,892 |
| 47 | no | 900 | 15,038 | 5,318 | 9,720 | 7,710 |
| 46 | no | 900 | 6,968 | 3,638 | 3,330 | 2,025 |
| 45–37 | not run | | | | | |

  - Finished levels (61–50): 40,806 models, 32,088 hard tables, **25,984 (81.0 %) pass Lemma E**. With the partial levels: 78.8 %; at u = 46 alone, 60.8 %.
  - Lemma-E failures by excess: 1 on 14,153 hard tables, 2 on 31, never 3.
  - Time per model rises from about 0.02 s at the top to 0.13 s at u = 46. The per-model Struct assertion is 20–50 % of the time.
  - The per-2-level growth of models (even 19.4, 4.8, 3.2, 2.5, 2.7) follows the N = 12 pattern (16.8, 4.8, 3.1, 2.9, 2.1, 1.5, 1.0), stretched over more levels.
- **Estimate (Stage C, assumed ratios printed in `sum429.txt`; NOT a measurement):**
  - levels u = 49…37 hold about 0.8 M to 9 M models;
  - at 0.1–0.3 s per model that is about 12 h to 390 h on 2 cores for the level part (mid case about 35–100 h);
  - phase 2 (exact LP classes) is extra, on the hard tables that fail Lemma E (about 20–40 % of hard tables at these levels).

## Predictions
- (1) max U in 50…54: FAILED (61).
- (2) the slowest level takes over 24 h on 2 cores: UNDECIDED (not measured).
- (3) Lemma E passes at least half of the hard tables: MET (81 %).
- (4) every level u ≥ 45 finishes within 900 s: FAILED (u = 49…46 did not).

## Process (two driver errors, both fixed before the results they would touch)
- **NOTE 1:** the prereg's search range [37, 55] assumed 55 crossing pairs (there are 66), and the wrapper printed "Σy ≥ 56 UNSAT" without solving it. That run was cancelled at 28 s and its logs renamed `void_*`. The fixed wrapper names only a stop formula it actually solved.
- **NOTE 2:** the 900 s cap used a solver interrupt that pysat's CaDiCaL does not support, so levels 48/49 ran 17 min with no output and were cancelled. The cap is now checked in the loop after each model.
- **NOTE 2's running totals were added by hand and were wrong** (corrected in the RESULT from the driver's sum). Two further hand-typed counts were corrected the same way. Rule for next time: every number comes from the driver's output.

## Reading
- A direct N = 14 run by the N = 12 route is a **multi-day job on 2 cores at best**, possibly weeks. It needs:
  - a faster driver: drop the full Struct build per model (only the crossing set is needed for the assertion), and restart the solver when the clause set grows;
  - or more cores (Bear's 4 once P425 and Fable are done; a cloud machine).
- **Lemma E removes about 4/5 of the hard tables from phase 2**, and the rest almost all have excess 1. So a proof of the excess-1 case (Fable's P428) would make the N = 14 computation largely unnecessary, and would also give every k.
- **Suggested next:** wait for Fable's P428 before investing in N = 14. If an N = 14 run is still wanted, first profile a faster driver on u = 46–48 (an hour), then decide.
