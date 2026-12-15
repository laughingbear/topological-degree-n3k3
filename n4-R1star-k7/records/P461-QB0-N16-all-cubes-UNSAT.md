# P461: QB0 at N = 16 is UNSAT on all 64 cubes (2026-12-15)

**Status: CONFIRMED by the batch-27 cold review** (register `register-batch27.md`, which wins over this record). Φ_OM ≤ 49 = B(15) at
N = 16, hence **R1\* at k = 7** (Lemma 35.5, Theorem 29.2(d)). The lemma clauses come from **Theorem 35.1, proof step 1** (QB(14) UNSAT ⇒
Φ_OM ≤ 36 on 14 labels). They do not come from Theorem 35.3, which the P457 prereg cited by mistake; 35.3 covers only N ≤ 13 (batch-27
E4).

Prereg and every log line: `../logs/prereg11-P457-P461-excerpt.txt`. Raw logs: `../logs/`. Code: `../code/`.

## The query
QB0 (from P457), at N = 16, n = 15:
- X(path 0..15) ≥ 50 = B(15) + 1;
- for each l, X(path minus l, l+1) ≤ B(13) = 36 (Addendum 35, at N − 2 = 14);
- a rank-4 chirotope Y on labels 0..15 and ∞, with χ(012) = + (the ∞ reorientation, which leaves X(path) unchanged).

This is the closed-polygon encoder EncP (`t6.py`, record P453, rerun by the batch-26 referee) plus `p457.py`. **No symmetry breaking and
no extra implied constraints.** A reversal (lex-leader) rule was tested and deliberately left out of the counted run.

The formula has 18,857 variables and 3,136,017 clauses, with the same sha256 on both machines (0e24f5a4…a528).

## How it ran
- **Streaming.** `p461.py` writes the formula to DIMACS once. Each cube streams the clauses into cadical153 (pysat), with the 6 cube
  literals as unit clauses. This cut memory to about 700 MB per job.
- **Cubes.** The 64 cubes are the signs of χ on (0,1,3), (0,1,4), (0,2,3), (0,2,4), (1,2,3), (1,2,4); a set bit means a minus sign.
- **Machines.** A free cloud machine ran 4 workers up from cube 0; a laptop VM ran 2–3 workers down from cube 63. The resumable
  `worker.sh` used mkdir claims, done/skip markers and a 6-hour cap per cube.

## Gates and controls (all logged)
| Check | Outcome |
|---|---|
| Rebuilt code, N = 12 (p457.py) | control SAT, X = 25 rechecked; query UNSAT. Matches P457 |
| Streamed solver, N = 12 | query UNSAT; control SAT, rechecked |
| Streamed solver, N = 14 query | UNSAT, 231.6 s |
| **N = 16 positive control** (K = 49) | **SAT** in 4,605 s. X = 49, max adjacent-pair-deleted sub-path = 36; GP, lifting and sub-paths rechecked by `check_model` |
| Crossing-count cardinality, N = 14 | UNSAT but slower (308 s vs 232 s). Not used |
| Reversal lex-leader, N = 12 | 25 models mapped correctly. Not used. The N = 14 test was stopped unfinished |

## Result
- **All 64 cubes are UNSAT.** This was checked from the raw per-cube JSON lines of both machines: the masks are exactly 0..63, nothing
  is SAT, and every line carries tag N16q_base.
- **Cube 36 was solved twice, independently:** 5,104 s and 5,055 s, both UNSAT. A second run of cube 37 (7,999 s, UNSAT) finished after
  the logs were archived; it is in the prereg excerpt only.
- **The "failed" entries 38 and 39 in the cloud machine's log** are duplicate runs that were stopped by pid on purpose. Both cubes were
  already UNSAT on the laptop. No cube failed.
- **Times:** 423 to 7,082 s per cube, median 2,329 s over the 64 cubes. Total 173,458 solver-seconds (cube 36 counted once, by its
  laptop run), or 178,561 including duplicates. Peak memory 756 MB.
- **Slowest cubes:** 37 (7,082 s), 38 (6,659 s), 25 (6,423 s), 26 (5,574 s), 41 (5,447 s).
