# P434: making the N = 14 (k = 6) level enumeration faster — design and benchmark only; the full run is ON HOLD (Opus 5.5, 2026-12-13, 11:49–13:05 PT) — UNREVIEWED

**Status: UNREVIEWED. Evidence and planning only; no claim about (E_LP) at N = 14.** The full run was not started (Bear put it on hold pending P433). Prereg entries P434 (11:49), INTERIM RESULT (12:24), INSTABOX NOTE (12:40), STEP 1–2 RESULT + STEP 3 PREREG (12:54), STEP 3 RESULT (13:00), ON HOLD (13:05) in `prereg11-P431-P435.txt`. Files: `tree/p434/pc/` (Bear's PC kernel workdir) and `tree/p434/instabox/` (a 4-vCPU cloud VM, `/data/p434` without the copied referee code).

## Code
- **`lev434.py`** (sha 01b0669a…57a1): a fork of the batch-21 referee's `lev21.py`. The CNF is copied verbatim; `r21lib` and `gadgets21` are imported unchanged from `referee-batch21/code`. Added:
  - band clauses (Lemma E′ + (E_LP) at N − 2): for each end e with a_e − 2b′_e ≤ n − 2, the clause NOT(band_e == current band pattern), where band L = pairs with i ≤ 2, band R = pairs with j ≥ n − 1, b′_e = max packing of `end_gadgets(N, e)`;
  - cube splitting on the first K of `CUBEPAIRS`;
  - a crossing-set assertion on every model.
- **`sched434.py`** (sha 00331fbb…2cd0): one cube per subprocess, resumable; flock claims, `.done` markers, `capped.txt`; each redone cube starts from emptied output files; `--reset` refuses while a scheduler for that level is alive.
- **`fp434.py`** (68296dd0…692a): fingerprint of a run (missing cubes, errors, duplicates, sha of the hard-table set).
- **`lev434b.py`**: benchmark variant only (solver, cardinality encoding, shared solver).

## Results
| test | outcome |
|---|---|
| B0 control, N = 12 | 899 hard, set-equal to the expected residue (batch-20 hard list ∩ no block/R6 packing ∩ E′ fails at both ends); 3,846 models vs 5,844 for the referee's R6-only run; 148 s wall, 4 processes |
| B1, N = 14 whole levels u = 50…38, 600 s cap | none finished |
| B1c, u = 46, 8 of 1,024 cubes (seed 434) | all finished; band clauses halve models (651 vs 1,485) but save ~13 % time |
| Instabox vs PC, same 8 cubes | 124.6 s vs 284.2 s; identical model counts per cube; ≈ 2.28× per core |
| profile | ~98 % of time in CaDiCaL `solve()`; ~1.1 s fixed setup per cube |
| solver variants (8 cubes) | baseline 181.7 s; shared solver 189.3 s (7/8); totalizer 205.5 s; glucose4 175.1 s (5/8) — no win |
| scheduler control, N = 12, K = 6 | PC even cubes: 67, sha MATCH; Instabox odd cubes with a forced kill + `--reset`: 832, 0 duplicates, sha MATCH; union = the 899 residue |
| bottom-level sample u = 38, 37 (16 cubes each) | all finished, none capped; 4 + 13 hard; per cube no costlier than u = 46 |

**Side test (post-hoc):** a recursive table-only bound (packing + Lemma E′, (E_LP) only on minors) settles 331 of the 899 N = 12 residue tables; the other 568 have excess exactly 1. A first version was circular (it used (E_LP) at N = 12 itself) and is marked void in `pc/psi_N12_residue.txt`.

**Process slips (all logged):** a `dict()` key clash crashed the first B0 summary (rerun); one B1c launch in the wrong working folder (void); the first Instabox control harness let two schedulers overlap (1 duplicate line; led to the `--reset` guard; logged, not used).

## Estimate for the full run (estimate only)
u = 49…37 (13 levels; u = 61…50 covered by the batch-21 referee): ~4–6.5 Instabox core-hours per sampled level, ~70 in all; PC + Instabox ≈ 5.75 Instabox-core equivalents, so ~12 h wall (10–15 h). Heavy-tailed; levels 39–45 and 47–49 not cube-sampled. Plus an LP pass on the hard residue.
